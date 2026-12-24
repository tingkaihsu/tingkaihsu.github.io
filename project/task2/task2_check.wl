(* ::Package:: *)
(* Task 2 of ../step5_explicit_M2_plan.md: the residue sum of the tri_1 triple-cut integrand (note lines 201-218)
   and the z-independent Gamma_eff built from p1slash, p2slash, p3perp-slash and gamma5.
   Conventions and kinematics are those of ../task1/item4_check.wl (note lines 106-112, 278, 289-296, t = 0).
   Parts:
     A  exact symbolic checks of the residue formulas (lines 203, 206, 217, 218)
     B  exact a1, a2, p3perp^2, D0 and numerical checks of the kinematic identities used
     C  general line-191 integrand with random matrices R, R', P, P', c_0..c_3, g_0..g_3 (tests the Box_2 term too):
        formula vs numerical contour integral of Gamma(z)/z
     D  the two SMEFT models: symbolic Gamma_eff in the basis {p1slash, p2slash, p3perp-slash, gamma5}, then
        ubar(p4) Gamma_eff u(p1) and the 4x4 matrix vs the contour integral of the DIRECT product of trees / z
   Only residue sums are formed; no single residue is evaluated or printed.
   Run:  wolframscript -file task2_check.wl      Output: task2_output.txt (redirected), results: task2_results.m *)

$FeynCalcStartupMessages = False;
Needs["FeynCalc`"];
SetDirectory[DirectoryName[$InputFileName]];
Print["==== Task 2 check: residue sum of Cut/z and Gamma_eff ===="];

sci[yv_] := If[yv == 0, "0", Module[{ex = Floor[Log10[yv]]}, ToString[NumberForm[yv/10^ex, {3, 2}]] <> "e" <> ToString[ex]]];
fmt[x_] := With[{a = Abs[x]}, If[a == 0, "<1e-" <> ToString[Floor[Accuracy[a]]], sci[SetPrecision[a, MachinePrecision]]]];

(* ================= Part A: exact residue formulas ================= *)
Print["--- Part A: exact symbolic checks of lines 203, 206, 217, 218 ---"];
(* D3(z) = D0 - 2 p3.lperp(z) = D0 - Aa/z - Bb z with Aa = 2 r p3.Q, Bb = 2 r p3.Qbar (line 106).
   lslash(z) = Lpar + r (Qs/z + Qbs z); everything is linear in lslash, so Qs, Qbs, Lpar can be treated as
   independent commuting symbols (R' only multiplies from the left).
   Transverse algebra: p3perp = 2(p3.Qbar) Q + 2(p3.Q) Qbar (since 2 Q.Qbar = 1, Q^2 = Qbar^2 = 0), so
   p3perpslash = (Bb Qs + Aa Qbs)/r and p3perp^2 = 4 (p3.Q)(p3.Qbar) = Aa Bb / r^2.
   Parametrize by the two roots of z D3 = 0:  Aa = Bb z1 z2, D0 = Bb (z1 + z2).  Then kappa := Bb (z2 - z1)
   satisfies kappa^2 = D0^2 - 4 p3perp^2 r^2 and kappa -> D0 when z1 -> 0, the branch of line 136. *)
Module[{z, z1, z2, Bb, r, Lpar, Qs, Qbs, RR, RP, Aa, D0, kap, D3, lsl, p3sl, p3q, lBox1, lhs, rhs, res1,
    w1, w2, z1u, z2u, E0, DU, Au, kap2, lBox2, res2, chkKap1, chkKap2, chkRoot1, chkRoot2},
  Aa = Bb z1 z2; D0 = Bb (z1 + z2); kap = Bb (z2 - z1);
  D3 = D0 - Aa/z - Bb z; lsl = Lpar + r (Qs/z + Qbs z); p3sl = (Bb Qs + Aa Qbs)/r; p3q = Aa Bb/r^2;
  chkKap1 = Simplify[kap^2 - (D0^2 - 4 p3q r^2)];
  chkRoot1 = Simplify[{(z D[D3, z]) /. z -> z1, z1 - 2 Aa/(D0 + kap)}];
  (* line 203, Box_1 part: Res at 0 and z1 of (RR + RP lslash)/(z D3) *)
  lhs = Residue[(RR + RP lsl)/(z D3), {z, 0}] + Residue[(RR + RP lsl)/(z D3), {z, z1}];
  w1 = 2 r^2/(D0 + kap);                         (* line 206 *)
  lBox1 = Lpar + w1 p3sl;
  rhs = (RR + RP lBox1)/kap;
  res1 = Simplify[lhs - rhs];
  Print["  Box_1: kappa^2 - (D0^2 - 4 p3perp^2 r^2) = ", chkKap1, ";  {z dD3/dz at z1 - kappa, z1 - 2A/(D0+kappa)} = ",
    Simplify[{chkRoot1[[1]] - kap, chkRoot1[[2]]}]];
  Print["         (Res_0 + Res_z1)[(R + R' lslash)/(z D3)] - (R + R' lslash_Box1)/kappa_Box1 = ", res1];
  (* Box_2: D_U = E0 - D3 with E0 = M^2 + s3 - s (line 124). z D_U = Bb z^2 + (E0 - D0) z + Aa = Bb (z - z1u)(z - z2u).
     Parametrize: Aa = Bb z1u z2u, E0 - D0 = -Bb (z1u + z2u); kappa_Box2 := Bb (z1u - z2u) -> (E0 - D0) as z1u -> 0. *)
  Module[{AaU, D0U, lslU, p3slU, p3qU, DUu, kapU, chkK2, chkR2, w2u, lhs2, rhs2},
    AaU = Bb z1u z2u; D0U = E0 + Bb (z1u + z2u); kapU = Bb (z1u - z2u);
    DUu = E0 - (D0U - AaU/z - Bb z);
    lslU = Lpar + r (Qs/z + Qbs z); p3slU = (Bb Qs + AaU Qbs)/r; p3qU = AaU Bb/r^2;
    chkK2 = Simplify[{kapU^2 - ((E0 - D0U)^2 - 4 p3qU r^2), (z D[DUu, z] /. z -> z1u) - kapU, (E0 - D0U) - (-Bb (z1u + z2u))}];
    lhs2 = Residue[(PP + PPp lslU)/(z DUu), {z, 0}] + Residue[(PP + PPp lslU)/(z DUu), {z, z1u}];
    w2u = -2 r^2/((E0 - D0U) + kapU);             (* line 206, second momentum *)
    rhs2 = (PP + PPp (Lpar + w2u p3slU))/kapU;
    Print["  Box_2: {kappa^2 - ((E0-D0)^2 - 4 p3perp^2 r^2), z dD_U/dz at z1 - kappa, check of E0-D0} = ", chkK2];
    Print["         (Res_0 + Res_z1)[(P + P' lslash)/(z D_U)] - (P + P' lslash_Box2)/kappa_Box2 = ", Simplify[lhs2 - rhs2]];
    (* the Box_1 pole term has no pole at z1u and vice versa (the roots are distinct): nothing else to add *)
  ];
  (* lines 217-218: z^0 coefficients, for i, k = 0..6, against direct Laurent extraction *)
  Module[{d3, ls, rho, sig, tau, bad = {}},
    d3 = D0s - As/z - Bs z;  ls = Ls + rr (Qs/z + Qbs z);
    rho[i_] := Sum[i!/((j!)^2 (i - 2 j)!) D0s^(i - 2 j) (As Bs)^j, {j, 0, Floor[i/2]}];
    tau[k_] := Sum[k!/(j! (j + 1)! (k - 2 j - 1)!) D0s^(k - 2 j - 1) (As Bs)^j, {j, 0, Floor[(k - 1)/2]}];
    Do[
      If[Simplify[Residue[d3^i/z, {z, 0}] - rho[i]] =!= 0, AppendTo[bad, {"c", i}]];
      If[Simplify[Residue[ls d3^i/z, {z, 0}] - (rho[i] Ls - rr^2 ((Bs Qs + As Qbs)/rr) tau[i])] =!= 0, AppendTo[bad, {"g", i}]],
      {i, 0, 6}];
    Print["  lines 217-218 (with r^2 p3perp^2 = A B, r^2 p3perpslash = r (B Qslash + A Qbarslash)), i, k = 0..6: failures = ", bad];
    Print["         e.g. i = k = 2:  Res_0 D3^2/z = ", rho[2], ",   tau_2 = ", tau[2], "   (line 220: D0^2 + 2 p3perp^2 r^2 and 2 D0)"];
  ];
];

(* ================= Part B: exact a1, a2, p3perp^2, D0 ================= *)
Print["--- Part B: exact kinematic quantities (t = 0) ---"];
lamK[x_, yy_, w_] := x^2 + yy^2 + w^2 - 2 x yy - 2 yy w - 2 w x;
P12 = (s - m^2 - s2)/2; P13 = (s - m^2 - s2)/2; P23 = (s2 + s3)/2;      (* t = 0 invariants, as in item4 *)
lam = lamK[s, m^2, s2];
alE = (2 M^2 s2 - (s - m^2) (s - m^2 - s2))/lam;                          (* line 110 *)
beE = (2 m^2 (s - m^2) - M^2 (s - m^2 - s2))/lam;                         (* line 111 *)
Str = 2 (m^2 (s - m^2)^2 + s2 M^4 - s2 M^2 (s + 3 m^2 - s2));
r2E = Str/(2 lam);                                                         (* line 112 *)
{a1E, a2E} = LinearSolve[{{m^2, P12}, {P12, s2}}, {P13, P23}];             (* p3perp . p1 = p3perp . p2 = 0 *)
a1E = Simplify[a1E]; a2E = Simplify[a2E];
p3qE = Simplify[s3 - a1E P13 - a2E P23];                                   (* p3perp^2 *)
D0E = Simplify[m^2 - s - 2 alE P13 - 2 beE P23];                           (* D3 at lperp = 0, from line 185 *)
Print["  a1 = ", InputForm[a1E], ",   check vs -(s-m^2-s2)(s2-s3)/lambda: ", Simplify[a1E + (s - m^2 - s2) (s2 - s3)/lam]];
Print["  a2 = ", InputForm[a2E], ",   check vs ((s-m^2-s2)^2 - 2 m^2 (s2+s3))/lambda: ", Simplify[a2E - ((s - m^2 - s2)^2 - 2 m^2 (s2 + s3))/lam]];
Print["  p3perp^2 = ", InputForm[Factor[p3qE]]];
Print["  D0 - beta (s2 - s3) = ", Simplify[D0E - beE (s2 - s3)], "   (line 126 at t = 0)"];
Print["  alpha p1 + beta p2 on the cut: 2 l_par.p1 + M^2 = ", Simplify[2 (alE m^2 + beE P12) + M^2],
  ",  2 l_par.p2 - (m^2 - s) = ", Simplify[2 (alE P12 + beE s2) - (m^2 - s)],
  ",  l_par^2 + r^2 - M^2 = ", Simplify[alE^2 m^2 + 2 alE beE P12 + beE^2 s2 + r2E - M^2]];

(* ================= numerical setup (same as task1/item4_check.wl) ================= *)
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

(* kinematics without z (item4's kinN, split so that l(z) is a function) *)
kin0[MM_, shat_, mm_, MR_, Gam_] := Module[
  {sv, s2v, s3v, E1, E2, pz, p1v, p2v, lamT, StrT, al, be, r, Q, Qb, E3, E4, pp, cth, sth, p3v, p4v, num},
  sv = shat MM^2; s2v = MR^2 - I Gam MR; s3v = Conjugate[s2v];
  E1 = (sv + mm^2 - s2v)/(2 Sqrt[sv]); E2 = (sv + s2v - mm^2)/(2 Sqrt[sv]);
  pz = Sqrt[sv - (mm + Sqrt[s2v])^2] Sqrt[sv - (mm - Sqrt[s2v])^2]/(2 Sqrt[sv]);
  p1v = {E1, 0, 0, pz}; p2v = {E2, 0, 0, -pz};
  lamT = lamK[sv, mm^2, s2v];
  StrT = 2 (mm^2 (sv - mm^2)^2 + s2v MM^4 - s2v MM^2 (sv + 3 mm^2 - s2v));
  al = (2 MM^2 s2v - (sv - mm^2) (sv - mm^2 - s2v))/lamT;
  be = (2 mm^2 (sv - mm^2) - MM^2 (sv - mm^2 - s2v))/lamT;
  r = Sqrt[StrT/(2 lamT)]; Q = {0, 1, I, 0}/2; Qb = -{0, 1, -I, 0}/2;
  E4 = (sv + mm^2 - s3v)/(2 Sqrt[sv]); E3 = (sv + s3v - mm^2)/(2 Sqrt[sv]);
  pp = Sqrt[lamK[sv, mm^2, s3v]]/(2 Sqrt[sv]);
  cth = (E1 E4 - mm^2)/(pz pp); sth = Sqrt[1 - cth^2];
  p4v = {E4, pp sth, 0, pp cth}; p3v = {E3, -pp sth, 0, -pp cth};
  num = {M -> MM, m -> mm, s -> sv, s2 -> s2v, s3 -> s3v};
  <|"p1" -> p1v, "p2" -> p2v, "p3" -> p3v, "p4" -> p4v, "s" -> sv, "m" -> mm, "M" -> MM, "s2" -> s2v, "s3" -> s3v,
    "al" -> al, "be" -> be, "r" -> r, "Q" -> Q, "Qb" -> Qb, "lpar" -> al p1v + be p2v, "num" -> num|>];
lOf[k_, zv_] := k["lpar"] + k["r"] (k["Q"]/zv + k["Qb"] zv);

(* derived exact quantities, evaluated with the exact formulas of Part B *)
derived[k_] := Module[{a1v, a2v, p3pv, p3qv, D0v, r2v, kap1, kap2, E0v, w1v, w2v, Av, Bv, roots1, roots2, z11, z12, z21, z22},
  a1v = a1E /. k["num"]; a2v = a2E /. k["num"]; p3qv = p3qE /. k["num"]; D0v = D0E /. k["num"]; r2v = r2E /. k["num"];
  p3pv = k["p3"] - a1v k["p1"] - a2v k["p2"];
  E0v = (M^2 - s + s3) /. k["num"];
  kap1 = D0v Sqrt[1 - 4 p3qv r2v/D0v^2];                       (* line 136, principal branch: argument near 1 *)
  kap2 = (E0v - D0v) Sqrt[1 - 4 p3qv r2v/(E0v - D0v)^2];       (* line 137 *)
  w1v = 2 r2v/(D0v + kap1); w2v = -2 r2v/((E0v - D0v) + kap2);  (* line 206 *)
  Av = 2 k["r"] dotN[k["p3"], k["Q"]]; Bv = 2 k["r"] dotN[k["p3"], k["Qb"]];
  z11 = 2 Av/(D0v + kap1); z12 = (D0v + kap1)/(2 Bv);          (* roots of B z^2 - D0 z + A *)
  z21 = -2 Av/((E0v - D0v) + kap2); z22 = -((E0v - D0v) + kap2)/(2 Bv);
  <|"a1" -> a1v, "a2" -> a2v, "p3perp" -> p3pv, "p3q" -> p3qv, "D0" -> D0v, "r2" -> r2v, "kap1" -> kap1, "kap2" -> kap2,
    "E0" -> E0v, "w1" -> w1v, "w2" -> w2v, "A" -> Av, "B" -> Bv, "zin" -> {z11, z21}, "zout" -> {z12, z22}|>];

(* contour integral (1/2 pi i) Oint f(z)/z dz on |z| = rho: with z = rho e^{i th}, dz/z = i dth, so it is the mean of f
   over the circle; the N-point trapezoidal rule is exact for Laurent terms z^n with |n| < N and its error from a
   pole at z_p is of order (|z_p|/rho)^N inside, (rho/|z_p|)^N outside. *)
contour[f_, rho_, nPts_] := Sum[f[rho Exp[2 Pi I j/nPts]], {j, 0, nPts - 1}]/nPts;
aliasBound[d_, rho_, nPts_] := "1e" <> ToString[Ceiling[nPts N[Max[Log10[Max[Abs[d["zin"]]]/rho], Log10[rho/Min[Abs[d["zout"]]]]]]]];
pickRho[d_] := Sqrt[Max[Abs[d["zin"]]] Min[Abs[d["zout"]]]];

Print["--- Part B (numerical): kinematic identities at shat = 3, m = 1, M_R = 0.7, Gamma = 0.2 ---"];
Print["  columns: M | p3perp.p1 | p3perp.p2 | p3perp^2 - formula | D3(z) - (D0 - 2 p3.lperp) | kappa1^2 - (D0^2-4p3perp^2 r^2) | D3(z11), D_U(z21) | z dD3/dz(z11) - kappa1 | |z11|, |z21| (inside) | |z12|, |z22| (outside)"];
Do[Module[{k = kin0[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5]], d, zt, D3f},
    d = derived[k]; zt = nN[3/10 + I/7];
    D3f[zz_] := dotN[lOf[k, zz] + k["p4"], lOf[k, zz] + k["p4"]] - k["m"]^2;
    Print["  ", MM, " | ", fmt[dotN[d["p3perp"], k["p1"]]], " | ", fmt[dotN[d["p3perp"], k["p2"]]], " | ",
      fmt[dotN[d["p3perp"], d["p3perp"]] - d["p3q"]], " | ",
      fmt[D3f[zt] - (d["D0"] - 2 dotN[k["p3"], lOf[k, zt] - k["lpar"]])], " | ",
      fmt[d["kap1"]^2 - (d["D0"]^2 - 4 d["p3q"] d["r2"])], " | ",
      fmt[D3f[d["zin"][[1]]]], ", ", fmt[d["E0"] - D3f[d["zin"][[2]]]], " | ",
      fmt[(d["A"]/d["zin"][[1]] - d["B"] d["zin"][[1]]) - d["kap1"]], " | ",
      sci /@ N[Abs[d["zin"]]], " | ", sci /@ N[Abs[d["zout"]]]]], {MM, {10, 100}}];

(* ================= Part C: general line-191 integrand with random matrices ================= *)
Print["--- Part C: general line 191 with random 4x4 R, R', P, P', c_0..c_3, g_0..g_3 (Box_2 term included) ---"];
SeedRandom[2027];
rmat := RandomComplex[{-1 - I, 1 + I}, {4, 4}, WorkingPrecision -> prec];
rhoC[i_, D0v_, X_] := Sum[i!/((j!)^2 (i - 2 j)!) D0v^(i - 2 j) X^j, {j, 0, Floor[i/2]}];
tauC[k_, D0v_, X_] := Sum[k!/(j! (j + 1)! (k - 2 j - 1)!) D0v^(k - 2 j - 1) X^j, {j, 0, Floor[(k - 1)/2]}];
Do[Module[{k = kin0[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5]], d, Rm, Rpm, Pm, Ppm, cm, gm, gam, eff, cont, rho, nP = 200, X},
    d = derived[k]; {Rm, Rpm, Pm, Ppm} = Table[rmat, 4]; cm = Table[rmat, 4]; gm = Table[rmat, 4];
    gam[zz_] := Module[{lv = lOf[k, zz], D3v, lsl},
      lsl = slashN[lv]; D3v = dotN[lv + k["p4"], lv + k["p4"]] - k["m"]^2;
      (Rm + Rpm . lsl)/D3v + (Pm + Ppm . lsl)/(d["E0"] - D3v) + Sum[cm[[i + 1]] D3v^i + gm[[i + 1]] . lsl D3v^i, {i, 0, 3}]];
    X = d["p3q"] d["r2"];
    eff = (Rm + Rpm . slashN[k["lpar"] + d["w1"] d["p3perp"]])/d["kap1"] +
      (Pm + Ppm . slashN[k["lpar"] + d["w2"] d["p3perp"]])/d["kap2"] +
      Sum[cm[[i + 1]] rhoC[i, d["D0"], X] + gm[[i + 1]] . (rhoC[i, d["D0"], X] slashN[k["lpar"]] - d["r2"] tauC[i, d["D0"], X] slashN[d["p3perp"]]), {i, 0, 3}];
    rho = pickRho[d];
    cont = contour[gam, rho, nP];
    Print["  M = ", MM, ": contour |z| = ", sci[N[rho]], ", ", nP, " points, aliasing bound ",
      aliasBound[d, rho, nP],
      ";  max|contour - Gamma_eff| / max|Gamma_eff| = ", fmt[Max[Abs[Flatten[cont - eff]]]/Max[Abs[Flatten[eff]]]],
      "  (max|Gamma_eff| ", fmt[Max[Abs[Flatten[eff]]]], ")"]], {MM, {10, 100}}];

(* ================= Part D: the two SMEFT models ================= *)
Print["--- Part D: SMEFT spin-0 and spin-1 models (R, R', c_0, g_0 from ../task1/item4_results.m) ---"];
res4 = Association[#[[1]] -> Association[#[[2]]] & /@ Get["../task1/item4_results.m"]] /. Dot -> DOT;
Print["  loaded models: ", Keys[res4], ";  P, P' = ", Values[{#["P"], #["P'lslash"]} & /@ res4],
  ";  number of c_i, g_k: ", Values[{Length[#["c"]], Length[#["g lslash"]]} & /@ res4]];

(* symbolic: p4 = p1 + p2 - p3, p3 = p3p + a1 p1 + a2 p2 with p3p = p3perp; q = l is replaced by l_Box1 or l_par *)
ScalarProduct[p1, p1] = m^2; ScalarProduct[p2, p2] = s2; ScalarProduct[p1, p2] = (s - m^2 - s2)/2;
ScalarProduct[p3p, p1] = 0; ScalarProduct[p3p, p2] = 0; ScalarProduct[p3p, p3p] = p3q;
toBasis[x_] := Module[{y},
  y = x /. GS[p4] -> GS[p1] + GS[p2] - GS[p3] /. GS[p3] -> GS[p3p] + a1 GS[p1] + a2 GS[p2];
  y = DotSimplify[y]; y = DiracSimplify[y]; y = DiracOrder[y]; y = DiracSimplify[y];
  Expand[FCE[y]]];
lBox1Sl = al GS[p1] + be GS[p2] + w1 GS[p3p];     (* l_Box1 = l_par + w1 p3perp, w1 = 2 r^2/(D0 + kappa1); GS[p3p] is p3perp-slash *)
lParSl = al GS[p1] + be GS[p2];
diracPart[t_] := Times @@ Cases[If[Head[t] === Times, List @@ t, {t}], _GS | _GA | _DOT];
collectBasis[x_] := Module[{terms = List @@ (Expand[x] + zzz) /. zzz -> 0, g},
  g = GroupBy[terms, diracPart];
  KeyValueMap[{#1, Collect[Together[Total[#2]/If[#1 === 1, 1, #1]], {w1, kap1}, Factor]} &, g]];

effSym = <||>;
KeyValueMap[Function[{name, dat},
  Module[{Rr = dat["R"], Rp = dat["R'lslash"], c0 = dat["c"][[1]], g0 = dat["g lslash"][[1]], effS, basis},
    effS = toBasis[(Rr + (Rp /. GS[q] -> lBox1Sl))/kap1] + toBasis[c0 + (g0 /. GS[q] -> lParSl)];
    basis = Select[collectBasis[effS], #[[2]] =!= 0 &];
    effSym[name] = effS;
    Print["  ", name, ": Gamma_eff = (R + R' lslash_Box1)/kappa_Box1 + c_0 + g_0 lslash_par, in the basis (",
      Length[basis], " structures; symbols al, be, a1, a2, w1, kap1, p3q = p3perp^2):"];
    Do[Print["     [", InputForm[b[[1]]], "]  x  ", InputForm[b[[2]]]], {b, basis}];
    Print["     free of q (no lslash left): ", FreeQ[effS, q], ";  free of p3, p4: ", FreeQ[effS, p3 | p4]];
  ]], res4];

(* numerics: the direct product of trees (copied from task1/item4_check.wl) *)
directGamma[J_, k_, lv_, cpl_] := Module[{p1v = k["p1"], p2v = k["p2"], p3v = k["p3"], p4v = k["p4"],
    mm = k["m"], sv = k["s"], MM = k["M"], yv = y /. cpl, yhv = yh /. cpl, ev = e /. cpl, D3v, P1n, P2n, L3n, Kn, Pn, Va, Vd},
  D3v = dotN[lv + p4v, lv + p4v] - mm^2;
  P1n = slashN[lv + p1v] + mm oneN; P2n = slashN[lv + p1v + p2v] + mm oneN;
  L3n = slashN[lv + p4v] + mm oneN; Kn = slashN[p3v + p4v] + mm oneN;
  If[J == 0,
    Va = yv PRn; Vd = yv PLn;
    (Vd . L3n . (yhv oneN) / D3v + (yhv oneN) . Kn . Vd/(sv - mm^2)) . P2n . (yhv oneN) . P1n . Va,
    Pn = Table[-etaN[[a, b]] + (etaN . lv)[[a]] (etaN . lv)[[b]]/MM^2, {a, 4}, {b, 4}];
    Sum[Pn[[a, b]] ((ev gamN[[a]]) . L3n . (yhv oneN)/D3v + (yhv oneN) . Kn . (ev gamN[[a]])/(sv - mm^2)) . P2n . (yhv oneN) . P1n . (ev gamN[[b]]),
      {a, 4}, {b, 4}]]];

symToMatrix[expr_, k_, d_, extra_] := Module[{terms, vec, vals},
  vec = <|p1 -> k["p1"], p2 -> k["p2"], p3p -> d["p3perp"]|>;
  vals = Join[{al -> k["al"], be -> k["be"], a1 -> d["a1"], a2 -> d["a2"], w1 -> d["w1"], kap1 -> d["kap1"], p3q -> d["p3q"]}, k["num"]];
  terms = List @@ (Expand[expr] + zzz) /. zzz -> 0 /. DOT -> inertDot;
  Total[((If[FreeQ[#, GS | GA], # oneN, #] /. {GS[x_] :> slashN[vec[x]], GA[5] -> g5N, GA[6] -> PRn, GA[7] -> PLn} /.
      inertDot -> Dot /. vals /. extra) &) /@ terms]];

(* holomorphic spinors, Dirac representation: u_I(p) = (pslash + m)(xi_I, 0)/sqrt(E + m), ubar_I(p) = (xi_I^T, 0)(pslash + m)/sqrt(E + m);
   no complex conjugation, so ubar_I(p) u_J(p) = 2 m delta_IJ and ubar pslash = m ubar hold for complex p as well *)
uSp[p_, mm_] := Table[(slashN[p] + mm oneN) . UnitVector[4, i]/Sqrt[p[[1]] + mm], {i, 2}];
ubSp[p_, mm_] := Table[UnitVector[4, i] . (slashN[p] + mm oneN)/Sqrt[p[[1]] + mm], {i, 2}];

SeedRandom[2026];
rc := RandomComplex[{-1 - I, 1 + I}, WorkingPrecision -> prec];
models = <|"spin-0 (complex psi0, chiral Yukawa y)" -> 0, "spin-1 (vector A, coupling e)" -> 1|>;
cpl = {y -> rc, yh -> rc, e -> rc};
Print["  random complex couplings (same for all M): ", N[cpl]];
numRes = <||>;
Do[Module[{k = kin0[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5]], d, rho, nP = 200, uu, ub, spinChk},
    d = derived[k]; rho = pickRho[d];
    uu = uSp[k["p1"], k["m"]]; ub = ubSp[k["p4"], k["m"]];
    spinChk = Max[Abs[Flatten[{Table[slashN[k["p1"]] . uu[[i]] - k["m"] uu[[i]], {i, 2}], Table[ub[[i]] . slashN[k["p4"]] - k["m"] ub[[i]], {i, 2}],
        Outer[Dot, ubSp[k["p1"], k["m"]], uu, 1] - 2 k["m"] IdentityMatrix[2], Outer[Dot, ub, uSp[k["p4"], k["m"]], 1] - 2 k["m"] IdentityMatrix[2]}]]];
    Print["  M = ", MM, ": spinor checks (pslash1 u = m u, ubar4 pslash4 = m ubar4, ubar u = 2m for p1 and p4): max residual ", fmt[spinChk],
      ";  contour |z| = ", sci[N[rho]], ", ", nP, " points, aliasing bound ",
      aliasBound[d, rho, nP]];
    KeyValueMap[Function[{name, J},
      Module[{cont, effN, mRes, sCont, sEff, sRes},
        cont = contour[directGamma[J, k, lOf[k, #], cpl] &, rho, nP];      (* (1/2 pi i) Oint Gamma_direct(z)/z dz *)
        effN = symToMatrix[effSym[name] /. cpl, k, d, {}];
        mRes = Max[Abs[Flatten[cont - effN]]]/Max[Abs[Flatten[effN]]];
        sCont = Outer[Dot, ub, cont . # & /@ uu, 1]; sEff = Outer[Dot, ub, effN . # & /@ uu, 1];
        sRes = Max[Abs[Flatten[sCont - sEff]]]/Max[Abs[Flatten[sEff]]];
        numRes[{name, MM}] = <|"ubar Gamma_eff u" -> sEff, "contour" -> sCont|>;
        Print["    ", name, ":"];
        Print["       4x4 matrix: max|contour - Gamma_eff| / max|Gamma_eff| = ", fmt[mRes], "   (max|Gamma_eff| ", fmt[Max[Abs[Flatten[effN]]]], ")"];
        Print["       ubar_I(p4) Gamma_eff u_J(p1), I,J = 1,2: max relative residual vs contour = ", fmt[sRes]];
        Print["       ubar Gamma_eff u (machine precision, for orientation) = ", N[sEff]];
      ]], models]], {MM, {10, 100}}];

Put[{"Gamma_eff (symbolic)" -> Normal[effSym], "derived symbols" ->
    {"al" -> alE, "be" -> beE, "r2" -> r2E, "a1" -> a1E, "a2" -> a2E, "p3q" -> p3qE, "D0" -> D0E,
     "kap1" -> "D0 Sqrt[1 - 4 p3q r2/D0^2], principal branch", "w1" -> "2 r2/(D0 + kap1)"},
   "numerical" -> Normal[numRes]}, "task2_results.m"];
Print["saved results to task2_results.m"];
Print["==== done ===="];
