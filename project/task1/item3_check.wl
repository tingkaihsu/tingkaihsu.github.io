(* ::Package:: *)
(* Task 1, item 3: contract the heavy indices with Pi^(J), J = 0, 1, 2, written with P^{mu nu} = -g^{mu nu} + l^mu l^nu/M^2.
   String (note line 243):  Pi_(mu)(nu) . S_cd^(mu) . P2 . (bS + bP g5) . P1 . A_a^(nu)
   S_cd, A_a: the item-2 bases (bare momenta; the A* hats 1/Lambda^k are overall factors and are dropped here).
   Checks:
     (1) Pi^(J) from P^{mu nu} equals the explicit polarisation sum (J = 1, 2), and is symmetric, traceless, transverse.
     (2) After FeynCalc reduction with l.l = M^2 and the four products of note line 185, every term has at most ONE lslash,
         and no l.p_j is left over (all came from line 185).
     (3) [in item3_numeric.wl] The reduced expression equals the direct numerical string on the cut kinematics (t = 0), random z.
   Run:  wolframscript -file item3_check.wl      Output: item3_output.txt, results: item3_results.m          *)

$FeynCalcStartupMessages = False;
Needs["FeynCalc`"];
Print["==== Item 3 check: contraction with Pi^(J) ===="];

(* ---------- symbolic setup (4 dimensions) ---------- *)
(* products with l: note line 185 and l^2 = M^2 (line 102) *)
ScalarProduct[l, l] = M^2;
ScalarProduct[l, p1] = -M^2/2;
ScalarProduct[l, p2] = (m^2 - s)/2;
ScalarProduct[l, p4] = (D3 - M^2)/2;
ScalarProduct[l, p3] = (m^2 - s - D3)/2;
(* external invariants at t = 0 (note line 176): p1^2 = p4^2 = m^2, p2^2 = s2, p3^2 = s3, t = 0, u = 2m^2 + s2 + s3 - s *)
ScalarProduct[p1, p1] = m^2; ScalarProduct[p2, p2] = s2; ScalarProduct[p3, p3] = s3; ScalarProduct[p4, p4] = m^2;
ScalarProduct[p1, p2] = (s - m^2 - s2)/2; ScalarProduct[p3, p4] = (s - m^2 - s3)/2;
ScalarProduct[p1, p4] = m^2;               (* t = 0 *)
ScalarProduct[p1, p3] = (s - m^2 - s2)/2; ScalarProduct[p2, p4] = (s - m^2 - s3)/2;
ScalarProduct[p2, p3] = (s2 + s3)/2;

PP[a_, b_] := -MT[a, b] + FV[l, a] FV[l, b]/M^2;
Pi0 = 1;
Pi1[mu_, nu_] := PP[mu, nu];
Pi2[m1_, m2_, n1_, n2_] := 1/2 (PP[m1, n1] PP[m2, n2] + PP[m1, n2] PP[m2, n1]) - 1/3 PP[m1, m2] PP[n1, n2];

P1s = GS[l] + GS[p1] + m;
P2s = GS[l] + GS[p1] + GS[p2] + m;
Bs = bS + bP GA5;

(* vertex a basis (item 2), gamma5 on the right; heavy indices nu1, nu2 *)
aBasis[0] := {{"1", 1}, {"g5", GA5}};
aBasis[1] := {{"gam", GA[nu1]}, {"p1", FV[p1, nu1]}, {"gam g5", GA[nu1] . GA5}, {"p1 g5", FV[p1, nu1] GA5}};
aBasis[2] := {{"gam p1", GA[nu1] FV[p1, nu2]}, {"p1 p1", FV[p1, nu1] FV[p1, nu2]},
              {"gam p1 g5", GA[nu1] . GA5 FV[p1, nu2]}, {"p1 p1 g5", FV[p1, nu1] FV[p1, nu2] GA5}};
(* vertex cd basis (item 2): carriers x Dirac {1, p3slash, g5, p3slash g5}; heavy indices mu1, mu2 *)
dirCD = {{"1", 1}, {"p3s", GS[p3]}, {"g5", GA5}, {"p3s g5", GS[p3] . GA5}};
carCD[0] := {{"", 1}};
carCD[1] := {{"p3", FV[p3, mu1]}, {"p4", FV[p4, mu1]}, {"gam", GA[mu1]}};
carCD[2] := {{"p3p3", FV[p3, mu1] FV[p3, mu2]}, {"p3p4", FV[p3, mu1] FV[p4, mu2]}, {"p4p4", FV[p4, mu1] FV[p4, mu2]},
             {"gam p3", GA[mu1] FV[p3, mu2]}, {"gam p4", GA[mu1] FV[p4, mu2]}};
cdBasis[J_] := Flatten[Table[{c[[1]] <> If[c[[1]] == "", "", " . "] <> d[[1]], DOT[c[[2]], d[[2]]]}, {c, carCD[J]}, {d, dirCD}], 1];

piJ[0] = 1; piJ[1] = Pi1[mu1, nu1]; piJ[2] = Pi2[mu1, mu2, nu1, nu2];

reduce[expr_] := Module[{r},
  r = Contract[expr];
  r = DiracSimplify[r];
  r = DiracOrder[r];            (* canonical order: l < p1 < p2 < p3 < p4, so any lslash moves to the far left and pairs contract *)
  r = DiracSimplify[r];
  Collect2[Expand[FCE[r]], {GS, GA5}]];

countL[expr_] := Module[{terms = List @@ Expand[expr + zzz] /. zzz -> 0},
  Max[Count[#, GS[l], Infinity] & /@ terms]];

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

(* ---------- check (1): Pi^(J) against explicit polarisation sums ---------- *)
Print["--- (1) Pi^(J) from P^{mu nu} vs explicit polarisation sum (upper indices) ---"];
Do[
  Module[{k = kinN[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5], rc], lv, v, e, Pup, sum1, eps2, sum2, Pi2up, trace, transv, sym},
    lv = k["l"];
    v = NullSpace[{etaN . lv}];
    e = {}; Do[Module[{w = vv}, Do[w = w + dotN[w, ei] ei, {ei, e}]; AppendTo[e, w/Sqrt[-dotN[w, w]]]], {vv, v}];  (* e_i.e_j = -delta_ij *)
    Pup = Table[-etaN[[a, b]] + lv[[a]] lv[[b]]/nN[MM]^2, {a, 4}, {b, 4}];
    sum1 = Sum[Outer[Times, ei, ei], {ei, e}];
    eps2 = Join[Table[(Outer[Times, e[[i]], e[[j]]] + Outer[Times, e[[j]], e[[i]]])/Sqrt[2], {i, 1, 2}, {j, i + 1, 3}] // Flatten[#, 1] &,
      {(Outer[Times, e[[1]], e[[1]]] - Outer[Times, e[[2]], e[[2]]])/Sqrt[2],
       (Outer[Times, e[[1]], e[[1]]] + Outer[Times, e[[2]], e[[2]]] - 2 Outer[Times, e[[3]], e[[3]]])/Sqrt[6]}];
    sum2 = Sum[Outer[Times, t, t], {t, eps2}];
    Pi2up = Table[1/2 (Pup[[a1, b1]] Pup[[a2, b2]] + Pup[[a1, b2]] Pup[[a2, b1]]) - 1/3 Pup[[a1, a2]] Pup[[b1, b2]], {a1, 4}, {a2, 4}, {b1, 4}, {b2, 4}];
    trace = Max@Abs@Flatten@Table[Sum[etaN[[a1, a2]] Pi2up[[a1, a2, b1, b2]], {a1, 4}, {a2, 4}], {b1, 4}, {b2, 4}];
    transv = Max@Abs@Flatten@Table[Sum[(etaN . lv)[[a1]] Pi2up[[a1, a2, b1, b2]], {a1, 4}], {a2, 4}, {b1, 4}, {b2, 4}];
    sym = Max@Abs@Flatten[Pi2up - Transpose[Pi2up, {2, 1, 3, 4}]];
    Print["  M=", MM, ": #pols J=1: ", Length[e], ", J=2: ", Length[eps2],
      " | max|sum_e e e - P| = ", fmt[Max@Abs@Flatten[sum1 - Pup]],
      " | max|sum eps eps - Pi2| = ", fmt[Max@Abs@Flatten[sum2 - Pi2up]],
      " | trace ", fmt[trace], ", l.Pi2 ", fmt[transv], ", sym ", fmt[sym],
      " | Tr Pi2 (= 2J+1) = ", ToString@NumberForm[Chop[SetPrecision[Sum[etaN[[a1, b1]] etaN[[a2, b2]] Pi2up[[a1, a2, b1, b2]], {a1, 4}, {a2, 4}, {b1, 4}, {b2, 4}], MachinePrecision]], 4]]],
  {MM, {10, 100}}];

(* ---------- checks (2) and (3): reduction of every basis pair ---------- *)
results = <||>;
Do[
  Module[{aB = aBasis[J], cdB = cdBasis[J], maxL = 0, leftL = 0, vars = {}, degD3 = 0, maxres = {}, t0 = AbsoluteTime[]},
    Do[
      Module[{str, red, ia = ia0, icd = icd0},
        str = piJ[J] DOT[cdB[[icd, 2]], P2s, Bs, P1s, aB[[ia, 2]]];
        red = reduce[str];
        results[{J, aB[[ia, 1]], cdB[[icd, 1]]}] = red;
        maxL = Max[maxL, countL[red]];
        leftL = leftL + Count[red, Pair[Momentum[l], _] | Pair[_, Momentum[l]] | SP[l, _] | SP[_, l] | FV[l, _], Infinity];
        vars = Union[vars, Cases[red, s | s2 | s3 | m | M | D3 | bS | bP, Infinity]];
        degD3 = Max[degD3, Exponent[Expand[red], D3]];
        Null],
      {ia0, Length[aB]}, {icd0, Length[cdB]}];
    Print["--- J = ", J, ": ", Length[aB], " x ", Length[cdB], " = ", Length[aB] Length[cdB], " basis pairs (time ",
      Round[AbsoluteTime[] - t0], " s) ---"];
    Print["  (2) max number of lslash in any term after reduction: ", maxL];
    Print["      leftover l.p_j / l^mu after substituting l^2 and line 185: ", leftL];
    Print["      symbols in the reduced coefficients: ", vars];
    Print["      highest power of D3 in any reduced string: ", degD3];
    Null],
  {J, 0, 2}];

(* a worked example to quote in the text: J = 1, gamma^nu at a, gamma^mu at cd *)
Print["--- example: J=1, A_a = gamma^nu, S_cd = gamma^mu (scalar b) ---"];
Print[InputForm[Collect2[results[{1, "gam", "gam . 1"}] /. bP -> 0, {GS, GA5}]]];

Put[Normal[results], "item3_results.m"];
Print["saved ", Length[results], " reduced strings to item3_results.m"];
Print["==== done ===="];
