(* ::Package:: *)
(* Task 4 of ../step5_explicit_M2_plan.md: size table of the four structures of Task 3 at t = 0,
     S1 = ubar u, S2 = Vtilde = ubar (p2slash - P/m) u, S3 = ubar g5 u, S4 = ubar p2slash g5 u,  P = p1.p2,
   evaluated with the explicit holomorphic spinors of Tasks 2-3 (ubar_I(p4), u_J(p1), I, J = 1, 2), and the Gram matrix
   G_ab = sum_{I,J} S_a^{IJ} conj(S_b^{IJ}) (true complex conjugation of the numbers).
   Fit n_a from max_{I,J} |S_a^{IJ}| ~ M^{n_a}; check that Ghat_ab = G_ab / M^{n_a + n_b} has a finite nonzero determinant.
   Kinematics as in Tasks 1-3: shat = 3, m = 1, M_R = 0.7, Gamma = 0.2 (plus Gamma = 0.1 as a side check), t = 0.
   No statement about F_a or Cut is made here (that is Task 5).
   Run:  wolframscript -file task4_check.wl > task4_output.txt      Results: task4_results.m *)

SetDirectory[DirectoryName[$InputFileName]];
Print["==== Task 4 check: sizes of S1..S4 and their Gram matrix at t = 0 ===="];
sci[yv_] := If[yv == 0, "0", Module[{ex = Floor[Log10[yv]]}, ToString[NumberForm[yv/10^ex, {3, 2}]] <> "e" <> ToString[ex]]];

prec = 80; nN[x_] := N[x, prec];
lamK[x_, yy_, w_] := x^2 + yy^2 + w^2 - 2 x yy - 2 yy w - 2 w x;
id2 = IdentityMatrix[2]; z2m = ConstantArray[0, {2, 2}];
sgm = PauliMatrix /@ {1, 2, 3};
g0n = ArrayFlatten[{{id2, z2m}, {z2m, -id2}}];
gsn = Table[ArrayFlatten[{{z2m, sgm[[k]]}, {-sgm[[k]], z2m}}], {k, 3}];
gamN = Prepend[gsn, g0n]; g5N = I g0n . gsn[[1]] . gsn[[2]] . gsn[[3]]; oneN = IdentityMatrix[4];
etaN = DiagonalMatrix[{1, -1, -1, -1}];
dotN[a_, b_] := a . etaN . b;
slashN[p_] := Sum[(etaN . p)[[i]] gamN[[i]], {i, 4}];
(* external kinematics: identical to kin0 of ../task2/task2_check.wl (only the external momenta are needed here) *)
kinExt[MM_, shat_, mm_, MR_, Gam_] := Module[{sv, s2v, s3v, E1, E2, pz, E3, E4, pp, cth, sth},
  sv = shat MM^2; s2v = MR^2 - I Gam MR; s3v = Conjugate[s2v];
  E1 = (sv + mm^2 - s2v)/(2 Sqrt[sv]); E2 = (sv + s2v - mm^2)/(2 Sqrt[sv]);
  pz = Sqrt[sv - (mm + Sqrt[s2v])^2] Sqrt[sv - (mm - Sqrt[s2v])^2]/(2 Sqrt[sv]);
  E4 = (sv + mm^2 - s3v)/(2 Sqrt[sv]); E3 = (sv + s3v - mm^2)/(2 Sqrt[sv]);
  pp = Sqrt[lamK[sv, mm^2, s3v]]/(2 Sqrt[sv]);
  cth = (E1 E4 - mm^2)/(pz pp); sth = Sqrt[1 - cth^2];
  <|"p1" -> {E1, 0, 0, pz}, "p2" -> {E2, 0, 0, -pz}, "p3" -> {E3, -pp sth, 0, -pp cth}, "p4" -> {E4, pp sth, 0, pp cth},
    "m" -> mm, "s" -> sv, "s2" -> s2v, "s3" -> s3v|>];
uSp[p_, mm_] := Table[(slashN[p] + mm oneN) . UnitVector[4, i]/Sqrt[p[[1]] + mm], {i, 2}];
ubSp[p_, mm_] := Table[UnitVector[4, i] . (slashN[p] + mm oneN)/Sqrt[p[[1]] + mm], {i, 2}];
sandw[mat_, ub_, uu_] := Outer[Dot, ub, mat . # & /@ uu, 1];
structs[k_] := Module[{mm = k["m"], Pv = dotN[k["p1"], k["p2"]], uu = uSp[k["p1"], k["m"]], ub = ubSp[k["p4"], k["m"]]},
  sandw[#, ub, uu] & /@ {oneN, slashN[k["p2"]] - Pv/mm oneN, g5N, slashN[k["p2"]] . g5N}];
gram[S_] := Table[Total[Flatten[S[[a]] Conjugate[S[[b]]]]], {a, 4}, {b, 4}];
cond[G_] := With[{ev = Abs[Eigenvalues[G]]}, Max[ev]/Min[ev]];

(* ---------- sanity checks on the inputs ---------- *)
Print["--- inputs ---"];
Do[Module[{k = kinExt[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5]], uu, ub},
    uu = uSp[k["p1"], k["m"]]; ub = ubSp[k["p4"], k["m"]];
    Print["  M = ", MM, ": t = (p1-p4)^2 = ", sci[N[Abs[dotN[k["p1"] - k["p4"], k["p1"] - k["p4"]]]]],
      ";  p1.p2 - P = ", sci[N[Abs[dotN[k["p1"], k["p2"]] - (k["s"] - 1 - k["s2"])/2]]],
      ";  max|Im p1|, max|Im p4| = ", sci[N[Max[Abs[Im[k["p1"]]]]]], ", ", sci[N[Max[Abs[Im[k["p4"]]]]]],
      ";  Dirac eq. residuals ", sci[N[Max[Abs[Flatten[{slashN[k["p1"]] . # - # & /@ uu, # . slashN[k["p4"]] - # & /@ ub}]]]]]]],
  {MM, {10, 1000}}];

(* ---------- size table ---------- *)
Mlist = {10, 30, 100, 300, 1000};
Mextra = {3000, 10000};
names = {"S1 = ubar u", "S2 = Vtilde", "S3 = ubar g5 u", "S4 = ubar p2slash g5 u"};
run[Gam_, Ms_] := Table[Module[{k = kinExt[nN[MM], nN[3], nN[1], nN[7/10], nN[Gam]], S},
    S = structs[k]; <|"M" -> MM, "S" -> S, "max" -> (Max[Abs[Flatten[#]]] & /@ S), "G" -> gram[S]|>], {MM, Ms}];
data = run[1/5, Join[Mlist, Mextra]];
Print["--- size table, Gamma = 0.2: max_{I,J} |S_a^{IJ}| ---"];
Print["  M | ", StringRiffle[names, " | "]];
Do[Print["  ", d["M"], " | ", StringRiffle[sci /@ N[d["max"]], " | "]], {d, data}];
slope[x1_, y1_, x2_, y2_] := N[Log[y2/y1]/Log[x2/x1]];
f3[x_] := If[Abs[x] < 10^-4, "~" <> sci[Abs[N[x]]], ToString[NumberForm[N[x], {7, 4}]]];
Print["  local slopes d log max|S_a| / d log M between consecutive M:"];
Do[Print["    ", data[[i, "M"]], " -> ", data[[i + 1, "M"]], ": ",
    Table[f3[slope[data[[i, "M"]], data[[i, "max", a]], data[[i + 1, "M"]], data[[i + 1, "max", a]]]], {a, 4}]],
  {i, Length[data] - 1}];
fitN = Table[Module[{pts = {Log10[N[#["M"]]], Log10[N[#[["max", a]]]]} & /@ Select[data, MemberQ[Mlist, #["M"]] &]},
    Coefficient[Fit[pts, {1, x}, x], x]], {a, 4}];
Print["  least-squares fit of log10 max|S_a| vs log10 M over the plan's M = 10, 30, 100, 300, 1000: n_a = ",
  f3 /@ fitN];
nInt = Round /@ fitN;
Print["  rounded exponents used below: n = ", nInt];
Print["  max|S_a| / M^{n_a} (should tend to constants):"];
Do[Print["    M = ", d["M"], ": ", sci /@ N[d["max"]/d["M"]^nInt]], {d, data}];

(* element by element, for the record (which spin entries carry the size) *)
Print["--- |S_a^{IJ}| for I, J = 1, 2 (rows I = 1, 2) at M = 10 and 1000 ---"];
Do[Print["  M = ", d["M"], ": ", Table[names[[a]] <> " " <> ToString[Map[sci, N[Abs[d["S"][[a]]]], {2}]], {a, 4}]],
  {d, Select[data, MemberQ[{10, 1000}, #["M"]] &]}];

(* ---------- Gram matrix ---------- *)
Print["--- Gram matrix G_ab = sum_{I,J} S_a conj(S_b), and Ghat = G_ab / M^(n_a + n_b) ---"];
Print["  M | cond(G) | det(Ghat) | cond(Ghat) | eigenvalues of Ghat"];
Do[Module[{G = d["G"], Gh},
    Gh = Table[G[[a, b]]/d["M"]^(nInt[[a]] + nInt[[b]]), {a, 4}, {b, 4}];
    Print["  ", d["M"], " | ", sci[N[cond[G]]], " | ", sci[N[Abs[Det[Gh]]]], " | ", sci[N[cond[Gh]]], " | ",
      sci /@ Sort[N[Abs[Eigenvalues[Gh]]]]]], {d, data}];
Module[{d = Last[data], Gh},
  Gh = Table[d["G"][[a, b]]/d["M"]^(nInt[[a]] + nInt[[b]]), {a, 4}, {b, 4}];
  Print["  Ghat at M = ", d["M"], " (machine precision): ", N[Chop[Gh, 10^-12]]]];
Print["  Hermiticity |G - G^dagger| / |G| (max over M): ",
  sci[Max[Table[N[Max[Abs[Flatten[d["G"] - ConjugateTranspose[d["G"]]]]]/Max[Abs[Flatten[d["G"]]]]], {d, data}]]]];

(* ---------- side check: Vtilde = O(s2 - s3) ---------- *)
Print["--- side check: dependence on Gamma (s2 - s3 = -2 i Gamma M_R) ---"];
data2 = run[1/10, {100, 1000}];
Do[Module[{d1 = SelectFirst[data, #["M"] == MM &], d2 = SelectFirst[data2, #["M"] == MM &]},
    Print["  M = ", MM, ": max|S_a|(Gamma = 0.2) / max|S_a|(Gamma = 0.1) = ", f3 /@ (d1["max"]/d2["max"])]],
  {MM, {100, 1000}}];

Put[{"n fit" -> fitN, "n" -> nInt, "table" -> ({#["M"], #["max"]} & /@ data),
     "Gram" -> ({#["M"], #["G"]} & /@ data)}, "task4_results.m"];
Print["saved results to task4_results.m"];
Print["==== done ===="];
