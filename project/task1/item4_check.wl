(* ::Package:: *)
(* Task 1, item 4: partial fractions in D3 and reconstruction of Gamma_{tri1}(z) for the two SMEFT models of the note
   ("SMEFT Applications"), with the choices confirmed by the user on 2026-11-23:
     spin 0:  X = psi^0 of a COMPLEX doublet Psi, light fermion = d quark (mass m) everywhere on the line.
              -y (psi0 dbar P_R d + psi0^* dbar P_L d): X absorbed at a -> y P_R ; X emitted at d_s, d_t -> y P_L.
     spin 1:  X = A (mass M), e (dbar_R Aslash d_R + Qbar_L Aslash Q_L + ...) -> e gamma^mu for the d quark.
   Higgs (phi) Yukawa at b, c_s, c_t: the SM coupling yh dbar d (pure scalar).
   No X-phi-S vertex and no contact term in either model, so the u-channel (Box_2 pole) and c_4 vanish: P = P' = 0.
   Vertex factors are written without the common factors of i and signs; the same expressions enter both sides of the
   comparison, so these overall factors do not affect the check.
   Line 191:  Gamma = (R + R' lslash)/D3 + (P + P' lslash)/D_U + sum_i c_i D3^i + sum_k g_k lslash D3^k.
   Here the loop momentum is called q so that FeynCalc's lexicographic DiracOrder puts lslash to the RIGHT of all
   pslash's (only a chiral projector or gamma5 may stand to its right), i.e. the R' lslash placement of line 191.
   Run:  wolframscript -file item4_check.wl       Output: item4_output.txt, results: item4_results.m        *)

$FeynCalcStartupMessages = False;
Needs["FeynCalc`"];
Print["==== Item 4 check: partial fractions in D3, SMEFT spin-0 and spin-1 models ===="];

(* ---------- symbolic setup: l.l = M^2 (line 102), the four products of line 185, t = 0 invariants (line 176) ---------- *)
ScalarProduct[q, q] = M^2;
ScalarProduct[q, p1] = -M^2/2;
ScalarProduct[q, p2] = (m^2 - s)/2;
ScalarProduct[q, p4] = (D3 - M^2)/2;
ScalarProduct[q, p3] = (m^2 - s - D3)/2;
ScalarProduct[p1, p1] = m^2; ScalarProduct[p2, p2] = s2; ScalarProduct[p3, p3] = s3; ScalarProduct[p4, p4] = m^2;
ScalarProduct[p1, p2] = (s - m^2 - s2)/2; ScalarProduct[p3, p4] = (s - m^2 - s3)/2;
ScalarProduct[p1, p4] = m^2;
ScalarProduct[p1, p3] = (s - m^2 - s2)/2; ScalarProduct[p2, p4] = (s - m^2 - s3)/2;
ScalarProduct[p2, p3] = (s2 + s3)/2;

PP[a_, b_] := -MT[a, b] + FV[q, a] FV[q, b]/M^2;
PR = (1 + GA5)/2; PL = (1 - GA5)/2;
P1s = GS[q] + GS[p1] + m;                (* lslash_1 + m *)
P2s = GS[q] + GS[p1] + GS[p2] + m;       (* lslash_2 + m *)
L3s = GS[q] + GS[p4] + m;                (* lslash_3 + m, l3 = l + p4 *)
Ks  = GS[p3] + GS[p4] + m;               (* s-channel numerator *)

(* model data: {J, Pi, V_a, V_d (at d_s and d_t)}; b = c_s = c_t = yh *)
models = <|
  "spin-0 (complex psi0, chiral Yukawa y)" -> {0, 1, y PR, y PL},
  "spin-1 (vector A, coupling e)" -> {1, PP[mu, nu], e GA[nu], e GA[mu]}|>;

reduce[expr_] := Module[{r},
  r = Contract[expr]; r = DiracSimplify[r]; r = DiracOrder[r]; r = DiracSimplify[r];
  Expand[FCE[r]]];
hasL[t_] := !FreeQ[t, GS[q]];
splitL[x_] := Module[{terms = List @@ (Expand[x] + zzz) /. zzz -> 0}, {Total[Select[terms, !hasL[#] &]], Total[Select[terms, hasL]]}];

(* ---------- numerical setup (same kinematics as items 1-3: note lines 106-112, 278, 289-296, t = 0) ---------- *)
prec = 50; nN[x_] := N[x, prec];
id2 = IdentityMatrix[2]; z2 = ConstantArray[0, {2, 2}];
sgm = PauliMatrix /@ {1, 2, 3};
g0n = ArrayFlatten[{{id2, z2}, {z2, -id2}}];
gsn = Table[ArrayFlatten[{{z2, sgm[[k]]}, {-sgm[[k]], z2}}], {k, 3}];
gamN = Prepend[gsn, g0n]; g5N = I g0n . gsn[[1]] . gsn[[2]] . gsn[[3]]; oneN = IdentityMatrix[4];
PRn = (oneN + g5N)/2; PLn = (oneN - g5N)/2;
etaN = DiagonalMatrix[{1, -1, -1, -1}];
dotN[a_, b_] := a . etaN . b;
slashN[p_] := Sum[(etaN . p)[[i]] gamN[[i]], {i, 4}];
lamK[x_, yy_, w_] := x^2 + yy^2 + w^2 - 2 x yy - 2 yy w - 2 w x;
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
  <|"l" -> lv, "p1" -> p1v, "p2" -> p2v, "p3" -> p3v, "p4" -> p4v, "s" -> sv,
    "num" -> {M -> MM, m -> mm, s -> sv, s2 -> s2v, s3 -> s3v, D3 -> dotN[lv + p4v, lv + p4v] - mm^2}|>];

SeedRandom[2026];
rc := RandomComplex[{-1 - I, 1 + I}, WorkingPrecision -> prec];
sci[yv_] := If[yv == 0, "0", Module[{ex = Floor[Log10[yv]]}, ToString[NumberForm[yv/10^ex, {3, 2}]] <> "e" <> ToString[ex]]];
fmt[x_] := With[{a = Abs[x]}, If[a == 0, "<1e-" <> ToString[Floor[Accuracy[a]]], sci[SetPrecision[a, MachinePrecision]]]];

toMatrix[expr_, k_, extra_] := Module[{terms, vec},
  vec = <|q -> k["l"], p1 -> k["p1"], p2 -> k["p2"], p3 -> k["p3"], p4 -> k["p4"]|>;
  terms = List @@ (Expand[expr] + zzz) /. zzz -> 0 /. DOT -> inertDot;
  Total[((If[FreeQ[#, GS | GA], # oneN, #] /. {GS[x_] :> slashN[vec[x]], GA[5] -> g5N, GA[6] -> PRn, GA[7] -> PLn} /.
      inertDot -> Dot /. k["num"] /. extra) &) /@ terms]];

(* direct product of trees, explicit matrices, true propagator 1/D3(z) *)
directGamma[model_, k_, MM_, cpl_] := Module[{J, lv = k["l"], p1v = k["p1"], p2v = k["p2"], p3v = k["p3"], p4v = k["p4"],
    mm = m /. k["num"], sv = k["s"], yv = y /. cpl, yhv = yh /. cpl, ev = e /. cpl, D3v, P1n, P2n, L3n, Kn, Pn, Va, Vd},
  J = models[model][[1]];
  D3v = dotN[lv + p4v, lv + p4v] - mm^2;
  P1n = slashN[lv + p1v] + mm oneN; P2n = slashN[lv + p1v + p2v] + mm oneN;
  L3n = slashN[lv + p4v] + mm oneN; Kn = slashN[p3v + p4v] + mm oneN;
  If[J == 0,
    Va = yv PRn; Vd = yv PLn;
    (Vd . L3n . (yhv oneN) / D3v + (yhv oneN) . Kn . Vd/(sv - mm^2)) . P2n . (yhv oneN) . P1n . Va,
    Pn = Table[-etaN[[a, b]] + (etaN . lv)[[a]] (etaN . lv)[[b]]/MM^2, {a, 4}, {b, 4}];
    Sum[Pn[[a, b]] ((ev gamN[[a]]) . L3n . (yhv oneN)/D3v + (yhv oneN) . Kn . (ev gamN[[a]])/(sv - mm^2)) . P2n . (yhv oneN) . P1n . (ev gamN[[b]]),
      {a, 4}, {b, 4}]]];

results = <||>;
KeyValueMap[Function[{name, data},
  Module[{J, Pi, Va, Vd, Nt, Ns, degT, Tn, Rr, Rp, poly, cList, gList, recon, maxL, chkSplit, worst = 0, scale = 0, t0 = AbsoluteTime[]},
    {J, Pi, Va, Vd} = data;
    (* t-channel numerator (multiplies 1/D3) and s-channel term (1/(s - m^2) is a constant) *)
    Nt = reduce[Pi DOT[Vd, L3s, yh, P2s, yh, P1s, Va]];
    Ns = reduce[Pi DOT[yh, Ks, Vd, P2s, yh, P1s, Va]]/(s - m^2);
    maxL = Max[Count[#, GS[q], Infinity] & /@ Join[List @@ (Expand[Nt] + zzz), List @@ (Expand[Ns] + zzz)]];
    (* partial fractions in the variable D3:  Nt/D3 = T0/D3 + sum_{n>=1} T_n D3^(n-1) *)
    degT = Exponent[Nt, D3];
    Tn = Table[Coefficient[Nt, D3, n], {n, 0, degT}];
    chkSplit = Expand[Nt - Sum[Tn[[n + 1]] D3^n, {n, 0, degT}]];
    {Rr, Rp} = splitL[Tn[[1]]];                       (* R (no lslash) and R' lslash *)
    poly = Expand[Sum[Tn[[n + 1]] D3^(n - 1), {n, 1, degT}] + Ns];
    cList = Table[splitL[Coefficient[poly, D3, i]][[1]], {i, 0, Exponent[poly, D3]}];
    gList = Table[splitL[Coefficient[poly, D3, i]][[2]], {i, 0, Exponent[poly, D3]}];
    recon = (Rr + Rp)/D3 + Sum[(cList[[i + 1]] + gList[[i + 1]]) D3^i, {i, 0, Length[cList] - 1}];
    results[name] = <|"J" -> J, "R" -> Rr, "R'lslash" -> Rp, "P" -> 0, "P'lslash" -> 0,
      "c" -> cList, "g lslash" -> gList, "Nt" -> Nt, "Ns" -> Ns|>;
    Print["--- ", name, ", J = ", J, " (symbolic time ", Round[AbsoluteTime[] - t0], " s) ---"];
    Print["  max number of lslash in any term: ", maxL];
    Print["  t-channel numerator: polynomial in D3 of degree ", degT, "; expansion residual ", chkSplit];
    Print["  (a) R and R' free of D3: ", FreeQ[{Rr, Rp}, D3], ";  c_i, g_k free of D3: ", FreeQ[{cList, gList}, D3],
      ";  pole numerators of the Box_2 pole: P = P' = 0 (no u-channel in this model)"];
    Print["      polynomial part: degree ", Length[cList] - 1, " in D3;  symbols in R, R', c_i, g_k: ",
      Union[Cases[{Rr, Rp, cList, gList}, m | M | s | s2 | s3 | y | yh | e, Infinity]]];
    Print["      lowest power of D3 in the t-numerator and in the polynomial part (must be >= 0): ",
      {Exponent[Nt, D3, Min], Exponent[poly, D3, Min]}];
    (* (b) reconstructed line-191 form vs direct product of trees at random z *)
    Do[
      Module[{k = kinN[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5], rc], cpl, lhs, rhs},
        cpl = {y -> rc, yh -> rc, e -> rc};
        lhs = directGamma[name, k, nN[MM], cpl];
        rhs = toMatrix[recon /. (cpl), k, {}];
        worst = Max[worst, Max[Abs[Flatten[lhs - rhs]]]/Max[Abs[Flatten[lhs]]]];
        scale = Max[scale, Max[Abs[Flatten[lhs]]]]],
      {MM, {10, 100, 1000}}, {rep, 3}];
    Print["  (b) reconstructed Gamma vs direct product of trees: M = 10, 100, 1000; 3 random complex z each; random complex y, yh, e:"];
    Print["      max relative residual ", fmt[worst], "   (max |entry| ", fmt[scale], ")"];
    Print["  R        = ", InputForm[Collect2[Rr, {GS, GA}]]];
    Print["  R' lslash = ", InputForm[Collect2[Rp, {GS, GA}]]];
    Do[Print["  c_", i - 1, "      = ", InputForm[Collect2[cList[[i]], {GS, GA}]]], {i, Length[cList]}];
    Do[Print["  g_", i - 1, " lslash = ", InputForm[Collect2[gList[[i]], {GS, GA}]]], {i, Length[gList]}];
  ]], models];

Put[Normal /@ Normal[results], "item4_results.m"];
Print["saved results to item4_results.m"];
Print["==== done ===="];
