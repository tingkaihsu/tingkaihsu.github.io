(* ::Package:: *)
(* Task 3 of ../step5_explicit_M2_plan.md: reduce ubar(p4) Gamma_eff u(p1) (Task 2) to the four invariant structures
     S1 = ubar u,  S2 = Vtilde = ubar (p2slash - P/m) u,  S3 = ubar g5 u,  S4 = ubar p2slash g5 u,
   with P = p1.p2 = (s - m^2 - s2)/2 (user's choice, 2026-11-24).
   Method: p3perp = (1 - a1) p1 + (1 - a2) p2 - p4 (exact a1, a2 from Task 2), gamma5 moved to the right, the rest ordered
   as p4slash ... p2slash ... p1slash, then ubar(p4) p4slash = m ubar(p4) on the left and p1slash u(p1) = m u(p1) on the right
   (p1slash g5 u = -m g5 u when g5 stands to the right of p1slash).
   Checks: (1) the reduction rules on random elements of the full 16-dim Dirac algebra; (2) both SMEFT models:
   sum_a F_a S_a vs ubar_I(p4) Gamma_eff u_J(p1) for all four I, J, vs the Task 2 contour integral of the direct
   product of trees, and the 4x4 identity (p4slash + m)(Gamma_eff - sum_a F_a Gamma_a)(p1slash + m) = 0.
   Run:  wolframscript -file task3_check.wl > task3_output.txt      Results: task3_results.m *)

$FeynCalcStartupMessages = False;
Needs["FeynCalc`"];
SetDirectory[DirectoryName[$InputFileName]];
Print["==== Task 3 check: reduction to S, Vtilde, ubar g5 u, ubar p2slash g5 u ===="];
sci[yv_] := If[yv == 0, "0", Module[{ex = Floor[Log10[yv]]}, ToString[NumberForm[yv/10^ex, {3, 2}]] <> "e" <> ToString[ex]]];
fmt[x_] := With[{a = Abs[x]}, If[a == 0, "<1e-" <> ToString[Floor[Accuracy[a]]], sci[SetPrecision[a, MachinePrecision]]]];

(* exact t = 0 kinematics, as in ../task2/task2_check.wl Part B *)
lamK[x_, yy_, w_] := x^2 + yy^2 + w^2 - 2 x yy - 2 yy w - 2 w x;
P12 = (s - m^2 - s2)/2; P24 = (s - m^2 - s3)/2;
lam = lamK[s, m^2, s2];
alE = (2 M^2 s2 - (s - m^2) (s - m^2 - s2))/lam;
beE = (2 m^2 (s - m^2) - M^2 (s - m^2 - s2))/lam;
Str = 2 (m^2 (s - m^2)^2 + s2 M^4 - s2 M^2 (s + 3 m^2 - s2));
r2E = Str/(2 lam);
a1E = -(s - m^2 - s2) (s2 - s3)/lam;
a2E = ((s - m^2 - s2)^2 - 2 m^2 (s2 + s3))/lam;
p3qE = m^2 (s2 - s3)^2/lam;
D0E = beE (s2 - s3);
PP = P12;                                                   (* P in Vtilde *)

(* ================= symbolic reduction ================= *)
ScalarProduct[p1, p1] = m^2; ScalarProduct[p2, p2] = s2; ScalarProduct[p4, p4] = m^2;
ScalarProduct[p1, p2] = P12; ScalarProduct[p1, p4] = m^2; ScalarProduct[p2, p4] = P24;   (* t = (p1 - p4)^2 = 0 *)
momList[x_] := Cases[{x}, GS[a_] :> a, Infinity];         (* momenta of a slash product, left to right *)
diracPart[t_] := Times @@ Cases[If[Head[t] === Times, List @@ t, {t}], _GS | _GA | _DOT];
(* reduce ubar(p4) X u(p1); returns {f1, f2, f3, f4} with
   ubar X u = f1 ubar u + f2 ubar p2slash u + f3 ubar g5 u + f4 ubar p2slash g5 u *)
reduceSandwich[x_] := Module[{y, terms, out = {0, 0, 0, 0}, bad = {}},
  y = x /. GS[p3p] -> (1 - a1) GS[p1] + (1 - a2) GS[p2] - GS[p4];
  y = DotSimplify[y]; y = DiracSimplify[y];                    (* gamma5 and chiral projectors end up rightmost *)
  y = FCE[y] /. GA[6] -> (1 + GA[5])/2 /. GA[7] -> (1 - GA[5])/2;
  y = Expand[FCE[DotSimplify[y]]];
  terms = List @@ (y + zzz) /. zzz -> 0;
  Do[Module[{dp = diracPart[t], c, has5, rest, ord, oterms},
      c = If[dp === 1, t, t/dp];
      has5 = !FreeQ[dp, GA[5]];
      If[(has5 && !MatchQ[dp, GA[5] | DOT[___, GA[5]]]) || Count[{dp}, GA[5], Infinity] > 1 || !FreeQ[dp, GA[6] | GA[7]], AppendTo[bad, {"gamma5 placement", dp}]];
      rest = If[has5, dp /. {DOT[a___, GA[5]] :> DOT[a], GA[5] -> 1}, dp] /. DOT[a_] :> a;
      ord = Expand[FCE[DiracOrder[DiracSimplify[rest], {p4, p2, p1}]]];
      oterms = List @@ (ord + zzz) /. zzz -> 0;
      Do[Module[{dq = diracPart[u], cu, L, fac = 1},
          cu = If[dq === 1, u, u/dq]; L = momList[dq];
          If[L =!= {} && First[L] === p4, fac *= m; L = Rest[L]];                (* ubar(p4) p4slash = m ubar(p4) *)
          If[L =!= {} && Last[L] === p1, fac *= If[has5, -m, m]; L = Most[L]];   (* p1slash (g5) u = (-)m (g5) u *)
          Which[L === {}, out[[If[has5, 3, 1]]] += c cu fac,
                L === {p2}, out[[If[has5, 4, 2]]] += c cu fac,
                True, AppendTo[bad, L]]], {u, oterms}]], {t, terms}];
  If[bad =!= {}, Print["  !! unreduced structures: ", Union[bad]]];
  out];
toF[f_] := {f[[1]] + PP/m f[[2]], f[[2]], f[[3]], f[[4]]};    (* ubar p2slash u = Vtilde + (P/m) S *)

Print["--- symbolic reduction ---"];
Print["  example: ubar p1slash p2slash u -> F = ", Simplify[toF[reduceSandwich[DOT[GS[p1], GS[p2]]]]], "   (expect {P, -m, 0, 0}, P = ", P12, ")"];
Print["  example: ubar p3perpslash u -> F = ", Simplify[toF[reduceSandwich[GS[p3p]]]]];
Print["  example: ubar p1slash p2slash p3perpslash g5 u -> F = ", Simplify[toF[reduceSandwich[DOT[GS[p1], GS[p2], GS[p3p], GA[5]]]]]];

res2 = Association[Get["../task2/task2_results.m"]];
effSym = Association[res2["Gamma_eff (symbolic)"]] /. Dot -> DOT;
Fsym = <||>;
KeyValueMap[Function[{name, ex}, Module[{f, F},
    f = reduceSandwich[ex]; F = Collect[#, {w1, kap1}, Factor] & /@ toF[f];
    Fsym[name] = F;
    Print["  ", name, " (symbols al, be, a1, a2, w1, kap1, p3q as in Task 2):"];
    Do[Print["     F", i, " = ", InputForm[F[[i]]]], {i, 4}]]], effSym];

(* ================= numerics (setup copied from ../task2/task2_check.wl) ================= *)
prec = 50; nN[x_] := N[x, prec];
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
  {sv, s2v, s3v, E1, E2, pz, p1v, p2v, lamT, al, be, E3, E4, pp, cth, sth, p3v, p4v, num},
  sv = shat MM^2; s2v = MR^2 - I Gam MR; s3v = Conjugate[s2v];
  E1 = (sv + mm^2 - s2v)/(2 Sqrt[sv]); E2 = (sv + s2v - mm^2)/(2 Sqrt[sv]);
  pz = Sqrt[sv - (mm + Sqrt[s2v])^2] Sqrt[sv - (mm - Sqrt[s2v])^2]/(2 Sqrt[sv]);
  p1v = {E1, 0, 0, pz}; p2v = {E2, 0, 0, -pz};
  lamT = lamK[sv, mm^2, s2v];
  al = (2 MM^2 s2v - (sv - mm^2) (sv - mm^2 - s2v))/lamT;
  be = (2 mm^2 (sv - mm^2) - MM^2 (sv - mm^2 - s2v))/lamT;
  E4 = (sv + mm^2 - s3v)/(2 Sqrt[sv]); E3 = (sv + s3v - mm^2)/(2 Sqrt[sv]);
  pp = Sqrt[lamK[sv, mm^2, s3v]]/(2 Sqrt[sv]);
  cth = (E1 E4 - mm^2)/(pz pp); sth = Sqrt[1 - cth^2];
  p4v = {E4, pp sth, 0, pp cth}; p3v = {E3, -pp sth, 0, -pp cth};
  num = {M -> MM, m -> mm, s -> sv, s2 -> s2v, s3 -> s3v};
  <|"p1" -> p1v, "p2" -> p2v, "p3" -> p3v, "p4" -> p4v, "m" -> mm, "al" -> al, "be" -> be, "num" -> num|>];
derivedT3[k_] := Module[{a1v, a2v, D0v, p3qv, r2v, kap1v},
  a1v = a1E /. k["num"]; a2v = a2E /. k["num"]; D0v = D0E /. k["num"]; p3qv = p3qE /. k["num"]; r2v = r2E /. k["num"];
  kap1v = D0v Sqrt[1 - 4 p3qv r2v/D0v^2];                       (* line 136, as in Task 2 *)
  <|"a1" -> a1v, "a2" -> a2v, "p3perp" -> k["p3"] - a1v k["p1"] - a2v k["p2"], "p3q" -> p3qv,
    "kap1" -> kap1v, "w1" -> 2 r2v/(D0v + kap1v)|>];
symVals[k_, d_] := Join[{al -> k["al"], be -> k["be"], a1 -> d["a1"], a2 -> d["a2"], w1 -> d["w1"], kap1 -> d["kap1"], p3q -> d["p3q"]}, k["num"]];
symToMatrix[expr_, k_, d_] := Module[{terms, vec},
  vec = <|p1 -> k["p1"], p2 -> k["p2"], p3p -> d["p3perp"], p4 -> k["p4"]|>;
  terms = List @@ (Expand[expr] + zzz) /. zzz -> 0 /. DOT -> inertDot;
  Total[((If[FreeQ[#, GS | GA], # oneN, #] /. {GS[x_] :> slashN[vec[x]], GA[5] -> g5N, GA[6] -> PRn, GA[7] -> PLn} /.
      inertDot -> Dot /. symVals[k, d]) &) /@ terms]];
uSp[p_, mm_] := Table[(slashN[p] + mm oneN) . UnitVector[4, i]/Sqrt[p[[1]] + mm], {i, 2}];
ubSp[p_, mm_] := Table[UnitVector[4, i] . (slashN[p] + mm oneN)/Sqrt[p[[1]] + mm], {i, 2}];
sandw[mat_, ub_, uu_] := Outer[Dot, ub, mat . # & /@ uu, 1];
GamBasis[k_] := With[{mm = k["m"], Pv = PP /. k["num"]}, {oneN, slashN[k["p2"]] - Pv/mm oneN, g5N, slashN[k["p2"]] . g5N}];

Print["--- check 1: reduction rules on random elements of the 16-dim algebra of p1slash, p2slash, p3perpslash, g5 ---"];
basis16 = Flatten[Table[Join[b, If[g == 1, {GA[5]}, {}]],
    {b, {{}, {GS[p1]}, {GS[p2]}, {GS[p3p]}, {GS[p1], GS[p2]}, {GS[p1], GS[p3p]}, {GS[p2], GS[p3p]}, {GS[p1], GS[p2], GS[p3p]}}}, {g, 0, 1}], 1];
basis16 = Which[Length[#] == 0, 1, Length[#] == 1, First[#], True, DOT @@ #] & /@ basis16;
Fbasis = toF[reduceSandwich[#]] & /@ basis16;
Print["  basis elements reduced: ", Length[Fbasis], " (each to 4 coefficients F_a)"];
Do[Print["     ", InputForm[basis16[[j]]], "  ->  F = ", InputForm[Simplify[Fbasis[[j]]]]], {j, 16}];
SeedRandom[7];
Do[Module[{k = kin0[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5]], d, uu, ub, worst = 0, gb, gdet},
    d = derivedT3[k]; uu = uSp[k["p1"], k["m"]]; ub = ubSp[k["p4"], k["m"]]; gb = GamBasis[k];
    gdet = Det[Table[dotN[u1, u2], {u1, {k["p1"], k["p2"], k["p4"]}}, {u2, {k["p1"], k["p2"], k["p4"]}}]];
    Do[Module[{cf = RandomComplex[{-1 - I, 1 + I}, 16, WorkingPrecision -> prec], lhs, rhs, Fn},
        lhs = sandw[Sum[cf[[j]] symToMatrix[basis16[[j]], k, d], {j, 16}], ub, uu];
        Fn = Sum[cf[[j]] (Fbasis[[j]] /. symVals[k, d]), {j, 16}];
        rhs = Sum[Fn[[a]] sandw[gb[[a]], ub, uu], {a, 4}];
        worst = Max[worst, Max[Abs[Flatten[lhs - rhs]]]/Max[Abs[Flatten[lhs]]]]], {rep, 5}];
    Print["  M = ", MM, ": Gram det of (p1, p2, p4) = ", sci[N[Abs[gdet]]], " (nonzero: the three momenta are independent);",
      "  5 random elements, max relative |ubar X u - sum F_a S_a| over I,J = ", fmt[worst]]], {MM, {10, 100, 1000}}];

Print["--- check 2: SMEFT models ---"];
SeedRandom[2026];
rc := RandomComplex[{-1 - I, 1 + I}, WorkingPrecision -> prec];
cpl = {y -> rc, yh -> rc, e -> rc};                      (* same draws as ../task2/task2_check.wl *)
Print["  couplings (identical to Task 2): ", N[cpl]];
num2 = Association[res2["numerical"]];
numRes = <||>;
Do[Module[{k = kin0[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5]], d, uu, ub, gb},
    d = derivedT3[k]; uu = uSp[k["p1"], k["m"]]; ub = ubSp[k["p4"], k["m"]]; gb = GamBasis[k];
    KeyValueMap[Function[{name, F}, Module[{effN, sEff, Fn, sF, proj, cont, r1, r2, r3, ref},
        effN = symToMatrix[effSym[name] /. cpl, k, d];
        sEff = sandw[effN, ub, uu];
        Fn = F /. cpl /. symVals[k, d];
        sF = Sum[Fn[[a]] sandw[gb[[a]], ub, uu], {a, 4}];
        ref = (slashN[k["p4"]] + k["m"] oneN) . effN . (slashN[k["p1"]] + k["m"] oneN);
        proj = (slashN[k["p4"]] + k["m"] oneN) . (effN - Sum[Fn[[a]] gb[[a]], {a, 4}]) . (slashN[k["p1"]] + k["m"] oneN);
        r1 = Max[Abs[Flatten[sF - sEff]]]/Max[Abs[Flatten[sEff]]];
        r3 = Max[Abs[Flatten[proj]]]/Max[Abs[Flatten[ref]]];
        cont = If[KeyExistsQ[num2, {name, MM}], Association[num2[{name, MM}]]["contour"], Missing[]];
        r2 = If[MissingQ[cont], "n/a (Task 2 ran M = 10, 100 only)", fmt[Max[Abs[Flatten[sF - cont]]]/Max[Abs[Flatten[cont]]]]];
        numRes[{name, MM}] = <|"F" -> Fn, "sumFS" -> sF|>;
        Print["  M = ", MM, ", ", name, ":"];
        Print["     sum F_a S_a vs ubar_I Gamma_eff u_J (I,J = 1,2): ", fmt[r1], ";  vs Task 2 contour of the direct trees: ", r2,
          ";  4x4 (p4slash+m)(Gamma_eff - sum F_a Gamma_a)(p1slash+m): ", fmt[r3]];
        Print["     F (machine precision, for orientation) = ", N[Fn]]]], Fsym]], {MM, {10, 100, 1000}}];

Put[{"P" -> PP, "F (symbolic)" -> Normal[Fsym], "F of the 16 basis elements" -> Thread[basis16 -> Fbasis], "numerical" -> Normal[numRes]}, "task3_results.m"];
Print["saved results to task3_results.m"];
Print["==== done ===="];
