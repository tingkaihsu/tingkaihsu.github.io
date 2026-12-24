(* ::Package:: *)
(* Task 1, item 3, check (3): compare the FeynCalc-reduced strings in item3_results.m with the direct numerical string
   (explicit Dirac matrices, Pi^(J) from P^{mu nu}) on the note's cut kinematics at t = 0, random complex z.
   Run after item3_check.wl:  wolframscript -file item3_numeric.wl                                                  *)
$FeynCalcStartupMessages = False;
Needs["FeynCalc`"];
results = Association[Get["item3_results.m"]];
(* ---------- numerical setup ---------- *)
prec = 50; nN[x_] := N[x, prec];
id2 = IdentityMatrix[2]; z2 = ConstantArray[0, {2, 2}];
sgm = PauliMatrix /@ {1, 2, 3};
g0n = ArrayFlatten[{{id2, z2}, {z2, -id2}}];
gsn = Table[ArrayFlatten[{{z2, sgm[[k]]}, {-sgm[[k]], z2}}], {k, 3}];
gamN = Prepend[gsn, g0n]; g5N = I g0n . gsn[[1]] . gsn[[2]] . gsn[[3]]; oneN = IdentityMatrix[4];
etaN = DiagonalMatrix[{1, -1, -1, -1}];
dotN[a_, b_] := a . etaN . b;
slashN[p_] := Sum[(etaN . p)[[i]] gamN[[i]], {i, 4}];
lamK[x_, y_, w_] := x^2 + y^2 + w^2 - 2 x y - 2 y w - 2 w x;
kinN[MM_, shat_, mm_, MR_, Gam_, zv_] := Module[
  {sv, s2v, s3v, E1, E2, pz, p1v, p2v, lamT, Str, al, be, r, Q, Qb, lv, E3, E4, pp, cth, sth, p3v, p4v},
  sv = shat MM^2; s2v = MR^2 - I Gam MR; s3v = Conjugate[s2v];
  E1 = (sv + mm^2 - s2v)/(2 Sqrt[sv]); E2 = (sv + s2v - mm^2)/(2 Sqrt[sv]);
  pz = Sqrt[sv - (mm + Sqrt[s2v])^2] Sqrt[sv - (mm - Sqrt[s2v])^2]/(2 Sqrt[sv]);
  p1v = {E1, 0, 0, pz}; p2v = {E2, 0, 0, -pz};
  lamT = lamK[sv, mm^2, s2v];
  Str = 2 (mm^2 (sv - mm^2)^2 + s2v MM^4 - s2v MM^2 (sv + 3 mm^2 - s2v));
  al = (2 MM^2 s2v - (sv - mm^2) (sv - mm^2 - s2v))/lamT;
  be = (2 mm^2 (sv - mm^2) - MM^2 (sv - mm^2 - s2v))/lamT;
  r = Sqrt[Str/(2 lamT)]; Q = {0, 1, I, 0}/2; Qb = -{0, 1, -I, 0}/2;
  lv = al p1v + be p2v + r (Q/zv + Qb zv);
  E4 = (sv + mm^2 - s3v)/(2 Sqrt[sv]); E3 = (sv + s3v - mm^2)/(2 Sqrt[sv]);
  pp = Sqrt[lamK[sv, mm^2, s3v]]/(2 Sqrt[sv]);
  cth = (E1 E4 - mm^2)/(pz pp); sth = Sqrt[1 - cth^2];
  p4v = {E4, pp sth, 0, pp cth}; p3v = {E3, -pp sth, 0, -pp cth};
  <|"l" -> lv, "p1" -> p1v, "p2" -> p2v, "p3" -> p3v, "p4" -> p4v,
    "num" -> {M -> MM, m -> mm, s -> sv, s2 -> s2v, s3 -> s3v, D3 -> dotN[lv + p4v, lv + p4v] - mm^2}|>];

SeedRandom[11];
rc := RandomComplex[{-1 - I, 1 + I}, WorkingPrecision -> prec];
sci[y_] := If[y == 0, "0", Module[{e = Floor[Log10[y]]}, ToString[NumberForm[y/10^e, {3, 2}]] <> "e" <> ToString[e]]];
fmt[x_] := With[{a = Abs[x]}, If[a == 0, "<1e-" <> ToString[Floor[Accuracy[a]]], sci[SetPrecision[a, MachinePrecision]]]];

(* FeynCalc expression (FCE form, Dirac matrices GS[...], GA[5]) -> numerical 4x4 matrix *)
toMatrix[expr_, k_, extra_] := Module[{terms, vec},
  vec = <|l -> k["l"], p1 -> k["p1"], p2 -> k["p2"], p3 -> k["p3"], p4 -> k["p4"]|>;
  (* replace FeynCalc's DOT by an inert head first: DOT acting on explicit lists would form outer products *)
  terms = List @@ (Expand[expr] + zzz) /. zzz -> 0 /. DOT -> inertDot;
  (* convert each term to a 4x4 matrix BEFORE summing; summing first would broadcast scalars into matrix entries *)
  Total[((If[FreeQ[#, GS | GA], # oneN, #] /. {GS[x_] :> slashN[vec[x]], GA[5] -> g5N} /. inertDot -> Dot /. k["num"] /. extra) &) /@ terms]];

(* numerical direct string *)
PiNum[k_, MM_] := Module[{ll = etaN . k["l"]}, Table[-etaN[[a, b]] + ll[[a]] ll[[b]]/MM^2, {a, 4}, {b, 4}]];  (* lower indices *)
(* structures as functions of upper index lists: a-side nu-list, cd-side mu-list *)
aNum[J_, k_] := Module[{p1v = k["p1"]}, Switch[J,
  0, {oneN &, g5N &},
  1, {gamN[[#[[1]]]] &, p1v[[#[[1]]]] oneN &, gamN[[#[[1]]]] . g5N &, p1v[[#[[1]]]] g5N &},
  2, {gamN[[#[[1]]]] p1v[[#[[2]]]] &, p1v[[#[[1]]]] p1v[[#[[2]]]] oneN &, gamN[[#[[1]]]] . g5N p1v[[#[[2]]]] &, p1v[[#[[1]]]] p1v[[#[[2]]]] g5N &}]];
cdNum[J_, k_] := Module[{p3v = k["p3"], p4v = k["p4"], dir, car},
  dir = {oneN, slashN[p3v], g5N, slashN[p3v] . g5N};
  car = Switch[J, 0, {oneN &},
    1, {p3v[[#[[1]]]] oneN &, p4v[[#[[1]]]] oneN &, gamN[[#[[1]]]] &},
    2, {p3v[[#[[1]]]] p3v[[#[[2]]]] oneN &, p3v[[#[[1]]]] p4v[[#[[2]]]] oneN &, p4v[[#[[1]]]] p4v[[#[[2]]]] oneN &,
        gamN[[#[[1]]]] p3v[[#[[2]]]] &, gamN[[#[[1]]]] p4v[[#[[2]]]] &}];
  Flatten[Table[With[{c = c, d = d}, (c[#] . d) &], {c, car}, {d, dir}]]];
directString[J_, k_, MM_, ia_, icd_, bSv_, bPv_] := Module[{Pn = PiNum[k, MM], A = aNum[J, k][[ia]], C = cdNum[J, k][[icd]], mid, mm = m /. k["num"]},
  mid = (slashN[k["l"] + k["p1"] + k["p2"]] + mm oneN) . (bSv oneN + bPv g5N) . (slashN[k["l"] + k["p1"]] + mm oneN);
  Switch[J,
    0, C[{}] . mid . A[{}],
    1, Sum[Pn[[a, b]] C[{a}] . mid . A[{b}], {a, 4}, {b, 4}],
    2, Sum[(1/2 (Pn[[a1, b1]] Pn[[a2, b2]] + Pn[[a1, b2]] Pn[[a2, b1]]) - 1/3 Pn[[a1, a2]] Pn[[b1, b2]]) C[{a1, a2}] . mid . A[{b1, b2}],
      {a1, 4}, {a2, 4}, {b1, 4}, {b2, 4}]]];


names[J_] := Module[{aN = Switch[J, 0, {"1", "g5"}, 1, {"gam", "p1", "gam g5", "p1 g5"}, 2, {"gam p1", "p1 p1", "gam p1 g5", "p1 p1 g5"}],
   car = Switch[J, 0, {""}, 1, {"p3", "p4", "gam"}, 2, {"p3p3", "p3p4", "p4p4", "gam p3", "gam p4"}], dir = {"1", "p3s", "g5", "p3s g5"}},
  {aN, Flatten[Table[c <> If[c == "", "", " . "] <> d, {c, car}, {d, dir}]]}];
Print["==== Item 3 check (3): reduced vs direct string ===="];
Do[
  Module[{nm = names[J], worst = 0, worstPair = None, cnt = 0},
    Do[
      Do[
        Module[{k = kinN[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5], rc], bSv = rc, bPv = rc, lhs, rhs, rel, red},
          red = results[{J, nm[[1, ia]], nm[[2, icd]]}];
          lhs = directString[J, k, nN[MM], ia, icd, bSv, bPv];
          rhs = toMatrix[red, k, {bS -> bSv, bP -> bPv}];
          rel = Max[Abs[Flatten[lhs - rhs]]]/Max[Abs[Flatten[lhs]]];
          cnt++;
          If[rel > worst || worstPair === None, worst = rel; worstPair = {MM, nm[[1, ia]], nm[[2, icd]], fmt[Max[Abs[Flatten[lhs]]]]}]],
        {MM, {10, 100}}, {rep, 2}],
      {ia, Length[nm[[1]]]}, {icd, Length[nm[[2]]]}];
    Print["  J = ", J, ": ", cnt, " comparisons (", Length[nm[[1]]] Length[nm[[2]]], " pairs x M = 10, 100 x 2 random z):  max relative residual ",
      fmt[worst], "   (at M, a, cd, scale = ", worstPair, ")"]],
  {J, 0, 2}];
Print["==== done ===="];
