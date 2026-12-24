(* ::Package:: *)
(* Task 1, item 1: reduce V_3(b) to b_S + b_P gamma5 between P_2 = (l2slash+m) and P_1 = (l1slash+m).
   Run:  wolframscript -file item1_check.wl
   Conventions: metric (+,-,-,-), Dirac representation, gamma5 = I g0 g1 g2 g3.               *)

Print["==== Item 1 check: vertex b ===="];

(* ---------- Dirac matrices ---------- *)
id2 = IdentityMatrix[2]; z2 = ConstantArray[0, {2, 2}];
sig = {PauliMatrix[1], PauliMatrix[2], PauliMatrix[3]};
g0 = ArrayFlatten[{{id2, z2}, {z2, -id2}}];
gs = Table[ArrayFlatten[{{z2, sig[[k]]}, {-sig[[k]], z2}}], {k, 3}];
gam = Prepend[gs, g0];                       (* gamma^mu, mu = 0..3 *)
g5 = I g0 . gs[[1]] . gs[[2]] . gs[[3]];
one = IdentityMatrix[4];
eta = DiagonalMatrix[{1, -1, -1, -1}];
dot[a_, b_] := a . eta . b;
slash[p_] := Sum[(eta . p)[[mu]] gam[[mu]], {mu, 4}];   (* p_mu gamma^mu *)

(* sanity: Clifford algebra *)
cliff = Table[gam[[a]] . gam[[b]] + gam[[b]] . gam[[a]] - 2 eta[[a, b]] one, {a, 4}, {b, 4}];
Print["Clifford residual (should be 0): ", Max[Abs[Flatten[cliff]]]];

(* ---------- Part A: symbolic check, generic complex on-shell l1, l2 ---------- *)
(* l1, l2 have arbitrary (complex) spatial parts; energies fixed by l1^2 = l2^2 = m^2. *)
l1 = {Sqrt[m^2 + a1^2 + a2^2 + a3^2], a1, a2, a3};
l2 = {Sqrt[m^2 + c1^2 + c2^2 + c3^2], c1, c2, c3};
L1 = slash[l1]; L2 = slash[l2];
P1 = L1 + m one; P2 = L2 + m one;

basis = {one, L1, L2, L2 . L1};               (* Gamma_i, i = 1..4 *)
V3b = Sum[v[i] basis[[i]], {i, 4}] + Sum[w[i] basis[[i]] . g5, {i, 4}];  (* general 8-element vertex *)

bS = v[1] + m (v[2] + v[3]) + m^2 v[4];
bP = w[1] + m (w[3] - w[2]) - m^2 w[4];

resA = Expand[P2 . V3b . P1 - P2 . (bS one + bP g5) . P1];
Print["Part A: symbolic residual P2.V3(b).P1 - P2.(bS+bP g5).P1, after Expand: ",
  Union[Flatten[Simplify[resA]]]];

(* the eight single-element identities, one by one *)
names = {"1", "l1slash", "l2slash", "l2slash.l1slash",
         "g5", "l1slash.g5", "l2slash.g5", "l2slash.l1slash.g5"};
elems = Join[basis, (# . g5) & /@ basis];
(* image of each element: {coefficient of 1, coefficient of g5} *)
images = {{1, 0}, {m, 0}, {m, 0}, {m^2, 0}, {0, 1}, {0, -m}, {0, m}, {0, -m^2}};
Do[
  r = Expand[P2 . elems[[k]] . P1 - P2 . (images[[k, 1]] one + images[[k, 2]] g5) . P1];
  Print["   P2.(", names[[k]], ").P1 = P2.(", images[[k, 1]], " + (", images[[k, 2]], ") g5).P1   residual: ",
    Union[Flatten[Simplify[r]]]],
  {k, 8}];

(* ---------- Part B: completeness and rank (numeric, generic complex momenta) ---------- *)
SeedRandom[20261122];
rnd := RandomComplex[{-1 - I, 1 + I}, WorkingPrecision -> 40];
mN = 13/10;
numRule = {m -> mN, a1 -> rnd, a2 -> rnd, a3 -> rnd, c1 -> rnd, c2 -> rnd, c3 -> rnd};
nr = numRule;
l1n = l1 /. nr; l2n = l2 /. nr;
L1n = slash[l1n]; L2n = slash[l2n];
P1n = L1n + mN one; P2n = L2n + mN one;
basN = Join[{one, L1n, L2n, L2n . L1n}, (# . g5) & /@ {one, L1n, L2n, L2n . L1n}];
Print["Part B1: rank of the 8 basis matrices (as 16-vectors), expect 8: ",
  MatrixRank[Flatten /@ basN, Tolerance -> 10^-25]];

(* other natural scalar structures built from l1, l2 must lie in the span *)
sigmn[mu_, nu_] := I/2 (gam[[mu]] . gam[[nu]] - gam[[nu]] . gam[[mu]]);
lo1 = eta . l1n; lo2 = eta . l2n;    (* lower-index components *)
sigll = Sum[sigmn[mu, nu] lo1[[mu]] lo2[[nu]], {mu, 4}, {nu, 4}];
(* eps_{mu nu rho sg} has lower indices: contract with UPPER l1^mu, l2^nu and upper gamma^rho gamma^sg; eps_{0123} = +1 *)
epsStr = Sum[LeviCivitaTensor[4][[mu, nu, rho, sg]] l1n[[mu]] l2n[[nu]] (gam[[rho]] . gam[[sg]]),
  {mu, 4}, {nu, 4}, {rho, 4}, {sg, 4}];
extra = <|"sigma^{mu nu} l1_mu l2_nu" -> sigll, "sigma^{mu nu} l1 l2 g5" -> sigll . g5,
  "eps_{mu nu rho sg} l1 l2 g^rho g^sg" -> epsStr, "l1slash.l2slash" -> L1n . L2n,
  "l1slash.l2slash.g5" -> L1n . L2n . g5, "g5.l1slash" -> g5 . L1n|>;
KeyValueMap[
  Print["   ", #1, " in span of the 8?  rank with it added = ",
    MatrixRank[Flatten /@ Append[basN, #2], Tolerance -> 10^-25]] &, extra];

(* identity used in the text: eps_{mu nu rho sg} gamma^rho gamma^sg = c sigma_{mu nu} g5; find c *)
sigLow[mu_, nu_] := Sum[eta[[mu, a]] eta[[nu, b]] sigmn[a, b], {a, 4}, {b, 4}];
epsGG[mu_, nu_] := Sum[LeviCivitaTensor[4][[mu, nu, rho, sg]] gam[[rho]] . gam[[sg]], {rho, 4}, {sg, 4}];
cEps = (epsGG[1, 2] . Inverse[sigLow[1, 2] . g5])[[1, 1]];
Print["   eps_{mu nu rho sg} g^rho g^sg = c sigma_{mu nu} g5 with c = ", cEps, " ; residual over all mu,nu: ",
  Max[Table[Max[Abs[Flatten[epsGG[a, b] - cEps sigLow[a, b] . g5]]], {a, 4}, {b, 4}]]];

(* after sandwiching, only 2 independent structures survive *)
sand = (P2n . # . P1n) & /@ basN;
Print["Part B2: rank of {P2.Gamma.P1} over the 8 elements, expect 2: ",
  MatrixRank[Flatten /@ sand, Tolerance -> 10^-25]];
Print["         rank of {P2.P1, P2.g5.P1}, expect 2: ",
  MatrixRank[Flatten /@ {P2n . P1n, P2n . g5 . P1n}, Tolerance -> 10^-25]];

(* ---------- Part C: on the actual triple cut of the note (lines 102-112, 276-296) ---------- *)
lam[x_, y_, zz_] := x^2 + y^2 + zz^2 - 2 x y - 2 y zz - 2 zz x;
cutCheck[MM_, shat_, mm_, MR_, Gam_, zv_] := Module[
  {s, s2, E1, E2, pz, p1, p2, lamT, Str, al, be, r, Q, Qb, l, l1c, l2c, P1c, P2c, vv, ww, Vc, bSc, bPc, res},
  s = shat MM^2; s2 = MR^2 - I Gam MR;
  E1 = (s + mm^2 - s2)/(2 Sqrt[s]); E2 = (s + s2 - mm^2)/(2 Sqrt[s]);
  pz = Sqrt[s - (mm + Sqrt[s2])^2] Sqrt[s - (mm - Sqrt[s2])^2]/(2 Sqrt[s]);
  p1 = {E1, 0, 0, pz}; p2 = {E2, 0, 0, -pz};
  lamT = lam[s, mm^2, s2];
  Str = 2 (mm^2 (s - mm^2)^2 + s2 MM^4 - s2 MM^2 (s + 3 mm^2 - s2));
  al = (2 MM^2 s2 - (s - mm^2) (s - mm^2 - s2))/lamT;
  be = (2 mm^2 (s - mm^2) - MM^2 (s - mm^2 - s2))/lamT;
  r = Sqrt[Str/(2 lamT)];
  Q = {0, 1, I, 0}/2; Qb = -{0, 1, -I, 0}/2;
  l = al p1 + be p2 + r (Q/zv + Qb zv);
  l1c = l + p1; l2c = l1c + p2;
  P1c = slash[l1c] + mm one; P2c = slash[l2c] + mm one;
  vv = Table[rnd, 4]; ww = Table[rnd, 4];
  Vc = Sum[vv[[i]] {one, slash[l1c], slash[l2c], slash[l2c] . slash[l1c]}[[i]], {i, 4}] +
       Sum[ww[[i]] {one, slash[l1c], slash[l2c], slash[l2c] . slash[l1c]}[[i]] . g5, {i, 4}];
  bSc = vv[[1]] + mm (vv[[2]] + vv[[3]]) + mm^2 vv[[4]];
  bPc = ww[[1]] + mm (ww[[3]] - ww[[2]]) - mm^2 ww[[4]];
  res = P2c . Vc . P1c - P2c . (bSc one + bPc g5) . P1c;
  (* a number that is zero to its working accuracy is printed as an upper bound "<1e-k" *)
  fmt[x_] := With[{a = Abs[x]}, If[a == 0, "<1e-" <> ToString[Floor[Accuracy[a]]], ToString[N[a, 4]]]];
  {ToString[Round[MM]], ToString[NumberForm[N[Re[zv]], 4]] <> " + " <> ToString[NumberForm[N[Im[zv]], 4]] <> " i",
   fmt[dot[l, l] - MM^2], fmt[dot[l1c, l1c] - mm^2], fmt[dot[l2c, l2c] - mm^2],
   fmt[dot[l1c, l2c] - (mm^2 - s2/2)], fmt[2 dot[l, p1] + MM^2], fmt[2 dot[l, p2] - (mm^2 - s)],
   fmt[Max[Abs[Flatten[res]]]], fmt[Max[Abs[Flatten[P2c . Vc . P1c]]]]}
];
Print["Part C: shat = 3, m = 1, M_R = 0.7, Gamma = 0.2, 50-digit arithmetic, random complex z."];
Print["Part C: on the triple cut. Columns: M, z, l^2-M^2, l1^2-m^2, l2^2-m^2, l1.l2-(m^2-s2/2),"];
Print["        2l.p1+M^2, 2l.p2-(m^2-s), max|residual|, max|P2.V.P1| (scale)"];
Do[
  Print["   ", StringRiffle[cutCheck[N[MM, 50], N[3, 50], N[1, 50], N[7/10, 50], N[1/5, 50], rnd], " | "]],
  {MM, {10, 100}}, {rep, 2}];

Print["==== done ===="];
