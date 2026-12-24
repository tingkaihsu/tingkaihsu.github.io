(* ::Package:: *)
(* Task 5 of ../step5_explicit_M2_plan.md: counting.
   Part A  exact large-M expansion of the Task 3 form factors F_a (SMEFT spin 0 and spin 1), compared with the Task 4
           targets F_a = O(M^(2 - n_a)), n = (0, 0, -2, 2).
   Part B  numerical check of the leading terms against the exact F_a.
   Part C  a model-independent numerical pipeline: contour integral of the DIRECT product of trees / z (as in Task 2),
           then F_a from the four sandwiches by solving the 4x4 linear system with the Task 4 structures. Validated on
           the SMEFT models, then applied to the plan's two test models:
             (i)  heavy vector with gamma^mu (gV + gA g5) at a, d_s, d_t (longitudinal mode);
             (ii) pseudovector Higgs coupling (g/mu) p3slash g5 at c_s and c_t, mu = m fixed (outside A* item 1),
                  with the spin-0 and the spin-1 heavy state.
   Part D  unit couplings, max_IJ |residue sum| / M^2, for comparison with the plan's "v8 Table 2 -> 11.0 M^2".
   Kinematics as in Tasks 1-4: shat = 3, m = 1, M_R = 0.7, Gamma = 0.2, t = 0.
   Run:  wolframscript -file task5_check.wl > task5_output.txt      Results: task5_results.m *)

SetDirectory[DirectoryName[$InputFileName]];
Print["==== Task 5 check: counting ===="];
sci[yv_] := If[yv == 0, "0", Module[{ex = Floor[Log10[yv]]}, ToString[NumberForm[yv/10^ex, {3, 2}]] <> "e" <> ToString[ex]]];
f3[x_] := If[Abs[x] < 10^-4, "~" <> sci[Abs[N[x]]], ToString[NumberForm[N[x], {7, 4}]]];
fmt[x_] := With[{a = Abs[x]}, If[a == 0, "<1e-" <> ToString[Floor[Accuracy[a]]], sci[SetPrecision[a, MachinePrecision]]]];
nTask4 = {0, 0, -2, 2};

(* ================= Part A: exact large-M expansion ================= *)
Print["--- Part A: exact large-M expansion of F_a (s = shat M^2, all other inputs fixed) ---"];
res3 = Association[Get["../task3/task3_results.m"]];
Fsym = Association[res3["F (symbolic)"]];
lamK[x_, yy_, w_] := x^2 + yy^2 + w^2 - 2 x yy - 2 yy w - 2 w x;
lam = lamK[s, m^2, s2];
exactRules = {al -> (2 M^2 s2 - (s - m^2) (s - m^2 - s2))/lam, be -> (2 m^2 (s - m^2) - M^2 (s - m^2 - s2))/lam,
  a1 -> -(s - m^2 - s2) (s2 - s3)/lam, a2 -> ((s - m^2 - s2)^2 - 2 m^2 (s2 + s3))/lam, p3q -> m^2 (s2 - s3)^2/lam};
r2E = (m^2 (s - m^2)^2 + s2 M^4 - s2 M^2 (s + 3 m^2 - s2))/lam;
D0E = (be /. exactRules) (s2 - s3);
kapE = D0E Sqrt[1 - 4 (p3q /. exactRules) r2E/D0E^2];
allRules = Join[{w1 -> 2 r2E/(D0E + kapE), kap1 -> kapE}, exactRules];
leading[ex_] := Module[{ser = Series[ex /. allRules /. s -> sh M^2 /. M -> 1/x, {x, 0, 2}], k},
  If[Normal[ser] === 0, {-Infinity, 0}, k = ser[[4]]/ser[[6]]; {-k, Simplify[SeriesCoefficient[ser, k]]}]];   (* F ~ c M^p *)
lead = <||>;
KeyValueMap[Function[{name, F}, Print["  ", name, ":"];
  Do[Module[{pc = leading[F[[a]]]},
      lead[{name, a}] = pc;
      Print["     F", a, " ~ M^", pc[[1]], "  x  ", InputForm[pc[[2]]], "     target M^", 2 - nTask4[[a]],
        If[pc[[1]] <= 2 - nTask4[[a]], "   OK", "   EXCEEDS TARGET"]]], {a, 4}]], Fsym];

(* ================= numerical setup (as in ../task2/task2_check.wl) ================= *)
prec = 60; nN[x_] := N[x, prec];
id2 = IdentityMatrix[2]; z2m = ConstantArray[0, {2, 2}];
sgm = PauliMatrix /@ {1, 2, 3};
g0n = ArrayFlatten[{{id2, z2m}, {z2m, -id2}}];
gsn = Table[ArrayFlatten[{{z2m, sgm[[k]]}, {-sgm[[k]], z2m}}], {k, 3}];
gamN = Prepend[gsn, g0n]; g5N = I g0n . gsn[[1]] . gsn[[2]] . gsn[[3]]; oneN = IdentityMatrix[4];
PRn = (oneN + g5N)/2; PLn = (oneN - g5N)/2;
etaN = DiagonalMatrix[{1, -1, -1, -1}];
dotN[a_, b_] := a . etaN . b;
slashN[p_] := Sum[(etaN . p)[[i]] gamN[[i]], {i, 4}];
kin0[MM_, shat_, mm_, MR_, Gam_] := Module[
  {sv, s2v, s3v, E1, E2, pz, p1v, p2v, lamT, StrT, al0, be0, r, Q, Qb, E3, E4, pp, cth, sth, p3v, p4v, num},
  sv = shat MM^2; s2v = MR^2 - I Gam MR; s3v = Conjugate[s2v];
  E1 = (sv + mm^2 - s2v)/(2 Sqrt[sv]); E2 = (sv + s2v - mm^2)/(2 Sqrt[sv]);
  pz = Sqrt[sv - (mm + Sqrt[s2v])^2] Sqrt[sv - (mm - Sqrt[s2v])^2]/(2 Sqrt[sv]);
  p1v = {E1, 0, 0, pz}; p2v = {E2, 0, 0, -pz};
  lamT = lamK[sv, mm^2, s2v];
  StrT = 2 (mm^2 (sv - mm^2)^2 + s2v MM^4 - s2v MM^2 (sv + 3 mm^2 - s2v));
  al0 = (2 MM^2 s2v - (sv - mm^2) (sv - mm^2 - s2v))/lamT;
  be0 = (2 mm^2 (sv - mm^2) - MM^2 (sv - mm^2 - s2v))/lamT;
  r = Sqrt[StrT/(2 lamT)]; Q = {0, 1, I, 0}/2; Qb = -{0, 1, -I, 0}/2;
  E4 = (sv + mm^2 - s3v)/(2 Sqrt[sv]); E3 = (sv + s3v - mm^2)/(2 Sqrt[sv]);
  pp = Sqrt[lamK[sv, mm^2, s3v]]/(2 Sqrt[sv]);
  cth = (E1 E4 - mm^2)/(pz pp); sth = Sqrt[1 - cth^2];
  p4v = {E4, pp sth, 0, pp cth}; p3v = {E3, -pp sth, 0, -pp cth};
  num = {M -> MM, m -> mm, s -> sv, s2 -> s2v, s3 -> s3v};
  <|"p1" -> p1v, "p2" -> p2v, "p3" -> p3v, "p4" -> p4v, "s" -> sv, "m" -> mm, "M" -> MM,
    "al" -> al0, "be" -> be0, "r" -> r, "Q" -> Q, "Qb" -> Qb, "lpar" -> al0 p1v + be0 p2v, "num" -> num|>];
lOf[k_, zv_] := k["lpar"] + k["r"] (k["Q"]/zv + k["Qb"] zv);
(* exact a1, a2, ... evaluated numerically; pole positions to place the contour *)
derived[k_] := Module[{nr = k["num"], a1v, a2v, D0v, p3qv, r2v, kap1v, E0v, kap2v, Av, Bv},
  a1v = a1 /. exactRules /. nr; a2v = a2 /. exactRules /. nr; D0v = D0E /. nr; p3qv = p3q /. exactRules /. nr; r2v = r2E /. nr;
  kap1v = D0v Sqrt[1 - 4 p3qv r2v/D0v^2]; E0v = (M^2 - s + s3) /. nr; kap2v = (E0v - D0v) Sqrt[1 - 4 p3qv r2v/(E0v - D0v)^2];
  Av = 2 k["r"] dotN[k["p3"], k["Q"]]; Bv = 2 k["r"] dotN[k["p3"], k["Qb"]];
  <|"a1" -> a1v, "a2" -> a2v, "p3perp" -> k["p3"] - a1v k["p1"] - a2v k["p2"], "p3q" -> p3qv, "kap1" -> kap1v,
    "w1" -> 2 r2v/(D0v + kap1v),
    "zin" -> {2 Av/(D0v + kap1v), -2 Av/((E0v - D0v) + kap2v)}, "zout" -> {(D0v + kap1v)/(2 Bv), -((E0v - D0v) + kap2v)/(2 Bv)}|>];
contour[f_, rho_, nPts_] := Sum[f[rho Exp[2 Pi I j/nPts]], {j, 0, nPts - 1}]/nPts;
pickRho[d_] := Sqrt[Max[Abs[d["zin"]]] Min[Abs[d["zout"]]]];
uSp[p_, mm_] := Table[(slashN[p] + mm oneN) . UnitVector[4, i]/Sqrt[p[[1]] + mm], {i, 2}];
ubSp[p_, mm_] := Table[UnitVector[4, i] . (slashN[p] + mm oneN)/Sqrt[p[[1]] + mm], {i, 2}];
sandw[mat_, ub_, uu_] := Outer[Dot, ub, mat . # & /@ uu, 1];
structs[k_, ub_, uu_] := Module[{mm = k["m"], Pv = dotN[k["p1"], k["p2"]]},
  sandw[#, ub, uu] & /@ {oneN, slashN[k["p2"]] - Pv/mm oneN, g5N, slashN[k["p2"]] . g5N}];
solveF[sand_, S_] := LinearSolve[Transpose[Flatten /@ S], Flatten[sand]];

(* general direct product of trees (generalizes directGamma of ../task1/item4_check.wl):
   model = <|"J" -> 0 or 1, "Va" -> matrix or function of index, "Vd" -> same, "Vb", "Vcs", "Vct" -> functions of k|> *)
directGen[model_, k_, lv_] := Module[{p1v = k["p1"], p2v = k["p2"], p3v = k["p3"], p4v = k["p4"], mm = k["m"], sv = k["s"],
    MM = k["M"], D3v, P1n, P2n, L3n, Kn, Pn, Vb, Vcs, Vct},
  D3v = dotN[lv + p4v, lv + p4v] - mm^2;
  P1n = slashN[lv + p1v] + mm oneN; P2n = slashN[lv + p1v + p2v] + mm oneN;
  L3n = slashN[lv + p4v] + mm oneN; Kn = slashN[p3v + p4v] + mm oneN;
  Vb = model["Vb"][k]; Vcs = model["Vcs"][k]; Vct = model["Vct"][k];
  If[model["J"] == 0,
    (model["Vd"] . L3n . Vct/D3v + Vcs . Kn . model["Vd"]/(sv - mm^2)) . P2n . Vb . P1n . model["Va"],
    Pn = Table[-etaN[[a, b]] + (etaN . lv)[[a]] (etaN . lv)[[b]]/MM^2, {a, 4}, {b, 4}];
    Sum[Pn[[a, b]] (model["Vd"][a] . L3n . Vct/D3v + Vcs . Kn . model["Vd"][a]/(sv - mm^2)) . P2n . Vb . P1n . model["Va"][b],
      {a, 4}, {b, 4}]]];

(* one evaluation: residue sum as a 4x4 matrix, its sandwiches, and F_a *)
evalModel[model_, MM_, nPts_: 200] := Module[{k = kin0[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5]], d, uu, ub, R, sand, S, F},
  d = derived[k]; uu = uSp[k["p1"], k["m"]]; ub = ubSp[k["p4"], k["m"]];
  R = contour[directGen[model, k, lOf[k, #]] &, pickRho[d], nPts];
  sand = sandw[R, ub, uu]; S = structs[k, ub, uu]; F = solveF[sand, S];
  <|"k" -> k, "d" -> d, "R" -> R, "sand" -> sand, "S" -> S, "F" -> F,
    "fitres" -> Max[Abs[Flatten[Sum[F[[a]] S[[a]], {a, 4}] - sand]]]/Max[Abs[Flatten[sand]]]|>];

(* models *)
cnst[x_] := (x &);
smeft0[y0_, yh0_] := <|"J" -> 0, "Va" -> y0 PRn, "Vd" -> y0 PLn, "Vb" -> cnst[yh0 oneN], "Vcs" -> cnst[yh0 oneN], "Vct" -> cnst[yh0 oneN]|>;
smeft1[e0_, yh0_] := <|"J" -> 1, "Va" -> (e0 gamN[[#]] &), "Vd" -> (e0 gamN[[#]] &), "Vb" -> cnst[yh0 oneN], "Vcs" -> cnst[yh0 oneN], "Vct" -> cnst[yh0 oneN]|>;
axial1[gV_, gA_, yh0_] := <|"J" -> 1, "Va" -> (gamN[[#]] . (gV oneN + gA g5N) &), "Vd" -> (gamN[[#]] . (gV oneN + gA g5N) &),
   "Vb" -> cnst[yh0 oneN], "Vcs" -> cnst[yh0 oneN], "Vct" -> cnst[yh0 oneN]|>;
pvVertex[g_, mu_] := Function[{k}, (g/mu) slashN[k["p3"]] . g5N];
pv0[y0_, yh0_, g_, mu_] := Join[smeft0[y0, yh0], <|"Vcs" -> pvVertex[g, mu], "Vct" -> pvVertex[g, mu]|>];
pv1[e0_, yh0_, g_, mu_] := Join[smeft1[e0, yh0], <|"Vcs" -> pvVertex[g, mu], "Vct" -> pvVertex[g, mu]|>];

(* ================= Part B: leading terms vs exact F_a ================= *)
Print["--- Part B: leading terms of Part A vs the exact F_a (Task 3), unit couplings ---"];
Do[Module[{k = kin0[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5]], d, vals},
    d = derived[k];
    vals = Join[{al -> k["al"], be -> k["be"], a1 -> d["a1"], a2 -> d["a2"], w1 -> d["w1"], kap1 -> d["kap1"], p3q -> d["p3q"],
        y -> 1, yh -> 1, e -> 1}, k["num"]];
    Print["  M = ", MM, ": (exact F_a) / (leading term), spin 0: ",
      Table[If[lead[{Keys[Fsym][[1]], a}][[1]] === -Infinity, "0", f3[N[Abs[(Fsym[Keys[Fsym][[1]]][[a]] /. vals)/
          (lead[{Keys[Fsym][[1]], a}][[2]] MM^lead[{Keys[Fsym][[1]], a}][[1]] /. {sh -> 3, y -> 1, yh -> 1} /. k["num"])]]]], {a, 4}],
      ";  spin 1: ",
      Table[If[lead[{Keys[Fsym][[2]], a}][[1]] === -Infinity, "0", f3[N[Abs[(Fsym[Keys[Fsym][[2]]][[a]] /. vals)/
          (lead[{Keys[Fsym][[2]], a}][[2]] MM^lead[{Keys[Fsym][[2]], a}][[1]] /. {sh -> 3, e -> 1, yh -> 1} /. k["num"])]]]], {a, 4}]]],
  {MM, {100, 1000, 10000}}];

(* ================= Part C: numerical pipeline ================= *)
Print["--- Part C1: pipeline validation on the SMEFT models (F_a from contour + linear solve vs exact Task 3 F_a) ---"];
SeedRandom[2026];
rc := RandomComplex[{-1 - I, 1 + I}, WorkingPrecision -> prec];
{yR, yhR, eR} = {rc, rc, rc};                         (* same draws as Tasks 2-3 *)
Do[Module[{r0 = evalModel[smeft0[yR, yhR], MM], r1 = evalModel[smeft1[eR, yhR], MM], ex0, ex1, vals},
    vals[r_] := Join[{al -> r["k"]["al"], be -> r["k"]["be"], a1 -> r["d"]["a1"], a2 -> r["d"]["a2"], w1 -> r["d"]["w1"],
        kap1 -> r["d"]["kap1"], p3q -> r["d"]["p3q"], y -> yR, yh -> yhR, e -> eR}, r["k"]["num"]];
    ex0 = Fsym[Keys[Fsym][[1]]] /. vals[r0]; ex1 = Fsym[Keys[Fsym][[2]]] /. vals[r1];
    Print["  M = ", MM, ": spin 0 max|F_pipeline - F_exact|/max|F_exact| = ", fmt[Max[Abs[r0["F"] - ex0]]/Max[Abs[ex0]]],
      " (fit residual ", fmt[r0["fitres"]], ");  spin 1: ", fmt[Max[Abs[r1["F"] - ex1]]/Max[Abs[ex1]]],
      " (fit residual ", fmt[r1["fitres"]], ")"]], {MM, {10, 100}}];

Mlist = {10, 30, 100, 300, 1000};
scan[label_, model_] := Module[{rows},
  rows = Table[Module[{r = evalModel[model, MM]},
      <|"M" -> MM, "F" -> r["F"], "cut" -> Max[Abs[Flatten[r["sand"]]]],
        "bound" -> Sum[Abs[r["F"][[a]]] Max[Abs[Flatten[r["S"][[a]]]]], {a, 4}], "fitres" -> r["fitres"]|>], {MM, Mlist}];
  Print["  ", label, ":"];
  Print["     M | |F1| | |F2| | |F3| | |F4| | max_IJ|Cut sum| / M^2 | sum_a |F_a| max|S_a| / M^2 | fit residual"];
  Do[Print["     ", rw["M"], " | ", StringRiffle[If[# < 10^-30 rw["cut"], "0", sci[#]] & /@ N[Abs[rw["F"]]], " | "], " | ", sci[N[rw["cut"]/rw["M"]^2]], " | ",
      sci[N[rw["bound"]/rw["M"]^2]], " | ", fmt[rw["fitres"]]], {rw, rows}];
  Print["     local slopes (300 -> 1000) of |F1..F4|, of max|Cut sum|: ",
    Table[If[Abs[rows[[5, "F", a]]] < 10^-30 rows[[5, "cut"]], "zero", f3[Log[Abs[rows[[5, "F", a]]]/Abs[rows[[4, "F", a]]]]/Log[1000/300]]], {a, 4}], ", ",
    f3[Log[rows[[5, "cut"]]/rows[[4, "cut"]]]/Log[1000/300]],
    "    (targets for F: ", 2 - nTask4, "; for Cut: 2)"];
  rows];

Print["--- Part C2: test models (random O(1) couplings) ---"];
SeedRandom[5];
{gVR, gAR, gPV} = {rc, rc, rc};
Print["  couplings: y, yh, e = ", N[{yR, yhR, eR}], ";  gV, gA = ", N[{gVR, gAR}], ";  pseudovector g = ", N[gPV], ", mu = m = 1"];
scans = <||>;
scans["SMEFT spin 0"] = scan["SMEFT spin 0 (reference)", smeft0[yR, yhR]];
scans["SMEFT spin 1"] = scan["SMEFT spin 1 (reference)", smeft1[eR, yhR]];
scans["axial"] = scan["(i) heavy vector, gamma^mu (gV + gA g5) at a, d_s, d_t", axial1[gVR, gAR, yhR]];
scans["axial pure"] = scan["(i') same, pure axial gV = 0", axial1[0, gAR, yhR]];
scans["pv0"] = scan["(ii) spin 0 with pseudovector (g/m) p3slash g5 at c_s, c_t", pv0[yR, yhR, gPV, 1]];
scans["pv1"] = scan["(ii') spin 1 with pseudovector (g/m) p3slash g5 at c_s, c_t", pv1[eR, yhR, gPV, 1]];

(* ================= Part C3: where the pseudovector result comes from ================= *)
(* Hand identity (to be checked here): with l2 = l3 + p3 and K = p3 + p4,
     (l3slash + m) p3slash g5 (l2slash + m) = -2m (l3slash + m) g5 (l2slash + m) - D3 g5 (l2slash + m),
     ubar(p4) p3slash g5 (Kslash + m) = -2m ubar(p4) g5 (Kslash + m) - (s - m^2) ubar(p4) g5,
   so (g/m) p3slash g5 at c_t and c_s = pseudoscalar -2 g g5 at both, plus the z-independent contact vertex
     C = -(g/m) (V_d g5 + g5 V_d)   (index mu on V_d for spin 1),
   which vanishes for V_d = gamma^mu and not for V_d = y P_L. *)
Print["--- Part C3: pseudovector = pseudoscalar (-2 g g5) + contact -(g/m)(V_d g5 + g5 V_d) ---"];
contactGen[model_, g_, mu_, k_, lv_] := Module[{p1v = k["p1"], mm = k["m"], MM = k["M"], P1n, P2n, Pn, Vb = model["Vb"][k]},
  P1n = slashN[lv + p1v] + mm oneN; P2n = slashN[lv + p1v + k["p2"]] + mm oneN;
  If[model["J"] == 0,
    (-(g/mu) (model["Vd"] . g5N + g5N . model["Vd"])) . P2n . Vb . P1n . model["Va"],
    Pn = Table[-etaN[[a, b]] + (etaN . lv)[[a]] (etaN . lv)[[b]]/MM^2, {a, 4}, {b, 4}];
    Sum[Pn[[a, b]] (-(g/mu) (model["Vd"][a] . g5N + g5N . model["Vd"][a])) . P2n . Vb . P1n . model["Va"][b], {a, 4}, {b, 4}]]];
psModel[base_, g_] := Join[base, <|"Vcs" -> cnst[-2 g g5N], "Vct" -> cnst[-2 g g5N]|>];
Do[Module[{base = If[J == 0, smeft0[yR, yhR], smeft1[eR, yhR]], pv, ps, k, zt, lhs, rhs},
    pv = Join[base, <|"Vcs" -> pvVertex[gPV, 1], "Vct" -> pvVertex[gPV, 1]|>]; ps = psModel[base, gPV];
    Do[k = kin0[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5]]; zt = nN[3/10 + I/7];
      (* the s-channel step uses ubar(p4) p4slash = m ubar(p4), so compare after (p4slash + m) on the left,
         whose rows span the ubar(p4) *)
      lhs = (slashN[k["p4"]] + k["m"] oneN) . directGen[pv, k, lOf[k, zt]];
      rhs = (slashN[k["p4"]] + k["m"] oneN) . (directGen[ps, k, lOf[k, zt]] + contactGen[base, gPV, 1, k, lOf[k, zt]]);
      Print["  spin ", J, ", M = ", MM, ": identity at a test z, max|(p4slash+m)(pv - ps - contact)| / max|(p4slash+m) pv| = ",
        fmt[Max[Abs[Flatten[lhs - rhs]]]/Max[Abs[Flatten[lhs]]]],
        ";  max|contact vertex C| = ", sci[N[Max[Abs[Flatten[If[J == 0, -(gPV) (base["Vd"] . g5N + g5N . base["Vd"]),
            Table[-(gPV) (base["Vd"][a] . g5N + g5N . base["Vd"][a]), {a, 4}]]]]]]]], {MM, {10, 1000}}]], {J, {0, 1}}];
Module[{base = smeft0[yR, yhR], rows},
  rows = Table[Module[{k = kin0[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5]], d, uu, ub, Rc},
      d = derived[k]; uu = uSp[k["p1"], k["m"]]; ub = ubSp[k["p4"], k["m"]];
      Rc = contour[contactGen[base, gPV, 1, k, lOf[k, #]] &, pickRho[d], 200];
      {MM, Max[Abs[Flatten[sandw[Rc, ub, uu]]]]}], {MM, {100, 300, 1000}}];
  Print["  spin 0: contact part alone, max_IJ |residue sum| / M^2 = ", {#[[1]], sci[N[#[[2]]/#[[1]]^2]]} & /@ rows,
    ";  slope 300 -> 1000: ", f3[Log[rows[[3, 2]]/rows[[2, 2]]]/Log[1000/300]]]];
scans["ps0"] = scan["spin 0 with the equivalent natural pseudoscalar -2 g g5 at c_s, c_t (no contact)", psModel[smeft0[yR, yhR], gPV]];

(* ================= Part D: unit couplings, for the v8 comparison ================= *)
Print["--- Part D: unit couplings (y = yh = e = 1), max_IJ |ubar Gamma_eff u| / M^2 ---"];
Do[Module[{r0 = evalModel[smeft0[1, 1], MM], r1 = evalModel[smeft1[1, 1], MM]},
    Print["  M = ", MM, ": spin 0: ", f3[Max[Abs[Flatten[r0["sand"]]]]/MM^2], ";  spin 1: ", f3[Max[Abs[Flatten[r1["sand"]]]]/MM^2]]],
  {MM, {100, 1000}}];

Put[{"leading" -> Normal[lead], "scans" -> Normal[scans]}, "task5_results.m"];
Print["saved results to task5_results.m"];
Print["==== done ===="];
