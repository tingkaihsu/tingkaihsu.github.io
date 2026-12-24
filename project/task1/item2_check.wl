(* ::Package:: *)
(* Task 1, item 2: reduce V_3^(nu)(a) and V_4^(mu)(cd) to the on-shell bases of previous_reply.md (Task 4).
   Run:  wolframscript -file item2_check.wl
   Conventions: metric (+,-,-,-), Dirac rep, gamma5 = I g0 g1 g2 g3, eps_{0123} = +1.
   Heavy indices are contracted with NULL TRANSVERSE polarisation vectors e (e.l = 0, e.e = 0):
   a rank-J symmetric traceless transverse tensor is fixed by its contractions with e^{x J}.        *)

$MaxExtraPrecision = 200;
Off[NumberForm::reqsigz];
prec = 50;
Print["==== Item 2 check: vertices a and cd ===="];

(* ---------- Dirac algebra ---------- *)
id2 = IdentityMatrix[2]; z2 = ConstantArray[0, {2, 2}];
sig = {PauliMatrix[1], PauliMatrix[2], PauliMatrix[3]};
g0 = ArrayFlatten[{{id2, z2}, {z2, -id2}}];
gs = Table[ArrayFlatten[{{z2, sig[[k]]}, {-sig[[k]], z2}}], {k, 3}];
gam = Prepend[gs, g0];  g5 = I g0 . gs[[1]] . gs[[2]] . gs[[3]];  one = IdentityMatrix[4];
eta = DiagonalMatrix[{1, -1, -1, -1}];
dot[a_, b_] := a . eta . b;
slash[p_] := Sum[(eta . p)[[mu]] gam[[mu]], {mu, 4}];
lc = LeviCivitaTensor[4];
(* eps(a,b,c,d) = eps_{mu nu rho sg} a^mu b^nu c^rho d^sg ; one slot may be "G" = gamma^rho (upper) *)
epsV[a_, b_, c_, d_] := Sum[lc[[i, j, k, l]] a[[i]] b[[j]] c[[k]] d[[l]], {i, 4}, {j, 4}, {k, 4}, {l, 4}];
epsG2[a_, c_, d_] := Sum[lc[[i, j, k, l]] a[[i]] gam[[j]] c[[k]] d[[l]], {i, 4}, {j, 4}, {k, 4}, {l, 4}]; (* eps(a, gamma, c, d) *)
sigab[a_, b_] := I (dot[a, b] one - slash[b] . slash[a]);     (* sigma^{mu nu} a_mu b_nu *)

(* 3-gamma identity used in the text, sign fixed by this check (eps^{0123} = -1):
   g^m g^n g^r = g^{mn} g^r + g^{nr} g^m - g^{mr} g^n + sgn * i eps^{s m n r} g_s g5 ; we test sgn = -1 and +1 *)
epsUp[i_, j_, k_, l_] := -lc[[i, j, k, l]];     (* eps^{0123} = -1 *)
gl = Table[Sum[eta[[mu, nu]] gam[[nu]], {nu, 4}], {mu, 4}];  (* gamma_mu *)
pesk[sgn_] := Max@Flatten@Table[Abs[gam[[a]] . gam[[b]] . gam[[c]] - (eta[[a, b]] gam[[c]] + eta[[b, c]] gam[[a]] - eta[[a, c]] gam[[b]]
        + sgn I Sum[epsUp[s, a, b, c] gl[[s]], {s, 4}] . g5)], {a, 4}, {b, 4}, {c, 4}];
Print["3-gamma identity residual with sgn = -1: ", pesk[-1], " ; with sgn = +1: ", pesk[1]];

(* ---------- kinematics of the note (lines 102-112, 124-126, 278, 289-296) ---------- *)
lam[x_, y_, w_] := x^2 + y^2 + w^2 - 2 x y - 2 y w - 2 w x;
kin[MM_, shat_, mm_, MR_, Gam_, zv_, cth_] := Module[
  {s, s2, s3, E1, E2, pz, p1, p2, lamT, Str, al, be, r, Q, Qb, lperp, l, E3, E4, pp, sth, p3, p4, cth0},
  s = shat MM^2; s2 = MR^2 - I Gam MR; s3 = Conjugate[s2];
  E1 = (s + mm^2 - s2)/(2 Sqrt[s]); E2 = (s + s2 - mm^2)/(2 Sqrt[s]);
  pz = Sqrt[s - (mm + Sqrt[s2])^2] Sqrt[s - (mm - Sqrt[s2])^2]/(2 Sqrt[s]);
  p1 = {E1, 0, 0, pz}; p2 = {E2, 0, 0, -pz};
  lamT = lam[s, mm^2, s2];
  Str = 2 (mm^2 (s - mm^2)^2 + s2 MM^4 - s2 MM^2 (s + 3 mm^2 - s2));
  al = (2 MM^2 s2 - (s - mm^2) (s - mm^2 - s2))/lamT;
  be = (2 mm^2 (s - mm^2) - MM^2 (s - mm^2 - s2))/lamT;
  r = Sqrt[Str/(2 lamT)];
  Q = {0, 1, I, 0}/2; Qb = -{0, 1, -I, 0}/2;
  lperp = r (Q/zv + Qb zv);  l = al p1 + be p2 + lperp;
  E4 = (s + mm^2 - s3)/(2 Sqrt[s]); E3 = (s + s3 - mm^2)/(2 Sqrt[s]);
  pp = Sqrt[lam[s, mm^2, s3]]/(2 Sqrt[s]);
  cth0 = (E1 E4 - mm^2)/(pz pp);                   (* t = (p1-p4)^2 = 0 *)
  If[cth === "forward", cth0 = cth0, cth0 = cth];
  sth = Sqrt[1 - cth0^2];
  p4 = {E4, pp sth, 0, pp cth0}; p3 = {E3, -pp sth, 0, -pp cth0};
  <|"s" -> s, "s2" -> s2, "s3" -> s3, "p1" -> p1, "p2" -> p2, "p3" -> p3, "p4" -> p4, "l" -> l,
    "l1" -> l + p1, "l2" -> l + p1 + p2, "lperp" -> lperp, "be" -> be, "m" -> mm, "M" -> MM|>
];

SeedRandom[7];
rc := RandomComplex[{-1 - I, 1 + I}, WorkingPrecision -> prec];
nN[x_] := N[x, prec];
sci[y_] := If[y == 0, "0", Module[{e = Floor[Log10[y]]}, If[Abs[e] <= 4, ToString[NumberForm[y, 4]],
     ToString[NumberForm[y/10^e, {4, 3}]] <> "e" <> ToString[e]]]];
fmt[x_] := With[{a = Abs[x]}, If[a == 0, "<1e-" <> ToString[Floor[Accuracy[a]]], sci[SetPrecision[a, MachinePrecision]]]];
cfmt[x_] := With[{y = SetPrecision[x, MachinePrecision]}, "(" <> If[Re[y] < 0, "-", ""] <> sci[Abs[Re[y]]] <> ") + (" <> If[Im[y] < 0, "-", ""] <> sci[Abs[Im[y]]] <> ") i"];

(* null transverse polarisations for a momentum l *)
nullPols[l_, n_] := Module[{es, G, c1, c2, c3, sol},
  es = NullSpace[{eta . l}];
  G = Table[dot[es[[i]], es[[j]]], {i, 3}, {j, 3}];
  Table[c1 = rc; c2 = rc;
    sol = c3 /. Solve[{c1, c2, c3} . G . {c1, c2, c3} == 0, c3];
    {c1, c2, First[sol]} . es, {n}]];

rank[mats_] := MatrixRank[mats, Tolerance -> 10^-30];
(* image of a list of structures: each structure is a function e -> 4x4 matrix *)
image[L_, R_, pols_, strs_] := Table[Flatten[Table[L . f[e] . R, {e, pols}]], {f, strs}];

(* ---------- the line-185 products and D3 (also needed in item 3) ---------- *)
Print["--- line 185 and line 124-126 at random z (t = 0): ---"];
Do[
  k = kin[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5], rc, "forward"];
  With[{l = k["l"], p1 = k["p1"], p2 = k["p2"], p3 = k["p3"], p4 = k["p4"], s = k["s"], m = k["m"]},
    D3 = dot[l + p4, l + p4] - m^2; D0 = k["be"] (k["s2"] - k["s3"]);
    Print["  M=", MM, ": t=", fmt[dot[p1 - p4, p1 - p4]], "  p4^2-m^2=", fmt[dot[p4, p4] - m^2],
      "  p3^2-s3=", fmt[dot[p3, p3] - k["s3"]], "  2l.p4-(D3-M^2)=", fmt[2 dot[l, p4] - (D3 - MM^2)],
      "  2l.p3-(m^2-s-D3)=", fmt[2 dot[l, p3] - (m^2 - s - D3)], "  D3-(D0-2 lperp.p3)=", fmt[D3 - (D0 - 2 dot[k["lperp"], p3])]]],
  {MM, {10, 100}}];

(* =====================================================================================
   Vertex a:  P1 . V^(nu)(a) . u(p1)    left P1 = l1slash + m, right (p1slash + m) = sum over u(p1) ubar(p1)
   ===================================================================================== *)
Print["--- Vertex a ---"];
basisA[J_, p1_, MM_] := If[J == 0, {one &, g5 &},
  {(dot[p1, #]/MM)^J one &, (dot[p1, #]/MM)^(J - 1) slash[#] &,
   (dot[p1, #]/MM)^J g5 &, (dot[p1, #]/MM)^(J - 1) slash[#] . g5 &}];

checkVertexA[MM_, J_] := Module[{k, l, l1, p1, m, L, R, pols, bas, extras, ib, ie, rb, rall},
  k = kin[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5], rc, "forward"];
  l = k["l"]; l1 = k["l1"]; p1 = k["p1"]; m = k["m"];
  L = slash[l1] + m one; R = slash[p1] + m one;
  pols = nullPols[l, 2 J + 4];
  bas = basisA[J, p1, MM];
  pe[e_] := dot[p1, e]/MM;
  extras = If[J == 0,
    {slash[l]/MM &, slash[l] . g5/MM &, sigab[p1, l]/MM^2 &, sigab[p1, l] . g5/MM^2 &, slash[l1] . slash[p1]/MM^2 &},
    {(dot[l1, #]/MM)^J one &, (dot[p1 + l1, #]/(2 MM))^J g5 &,
     pe[#]^(J - 1) sigab[#, l]/MM &, pe[#]^(J - 1) sigab[#, l] . g5/MM &,
     pe[#]^(J - 1) slash[#] . slash[l]/MM &, pe[#]^(J - 1) slash[l] . slash[#] . g5/MM &,
     pe[#]^(J - 1) epsG2[#, p1, l]/MM^2 &, pe[#]^(J - 1) epsG2[#, p1, l] . g5/MM^2 &,
     pe[#]^(J - 1) slash[#] . slash[p1] . slash[l]/MM^2 &,
     If[J >= 2, (pe[#]^(J - 2) epsG2[#, p1, l] . epsG2[#, p1, l]/MM^4) &, (0 one) &],
     If[J >= 2, (pe[#]^(J - 2) slash[#] . slash[l] . slash[#]/MM) &, (0 one) &]}];
  ib = image[L, R, pols, bas]; ie = image[L, R, pols, extras];
  {MM, J, Length[bas], rank[ib], rank[Join[ib, ie]], MatrixRank[L, Tolerance -> 10^-30], MatrixRank[R, Tolerance -> 10^-30]}
];
Print["  columns: M, J, #basis, rank(basis images), rank(basis+extras images), rank P1, rank (p1slash+m)"];
Do[Print["  ", checkVertexA[MM, J]], {MM, {10, 100}}, {J, 0, 3}];

(* analytic reduction rules at vertex a (J = 1 pieces; multiply by (p1.e)^(J-1) for general J) *)
Print["  analytic rules at vertex a (residual max|P1.(lhs - rhs).(p1slash+m)| over 6 null e, and scale):"];
rulesA[p1_, l_, l1_, m_, MM_] := {
  {"lslash -> 0", slash[l] &, 0 one &},
  {"lslash g5 -> 2m g5", slash[l] . g5 &, 2 m g5 &},
  {"sigma(p1,l) -> -i M^2/2", sigab[p1, l] &, -I MM^2/2 one &},
  {"sigma(p1,l) g5 -> i(2m^2-M^2/2) g5", sigab[p1, l] . g5 &, I (2 m^2 - MM^2/2) g5 &},
  {"e.l1 -> e.p1", dot[l1, #] one &, dot[p1, #] one &},
  {"eslash lslash -> 2 e.p1 - 2m eslash", slash[#] . slash[l] &, 2 dot[p1, #] one - 2 m slash[#] &},
  {"sigma(e,l) -> 2i e.p1 - 2i m eslash", sigab[#, l] &, 2 I dot[p1, #] one - 2 I m slash[#] &},
  {"eslash lslash g5 -> 2 e.p1 g5", slash[#] . slash[l] . g5 &, 2 dot[p1, #] g5 &},
  {"sigma(e,l) g5 -> 2i e.p1 g5", sigab[#, l] . g5 &, 2 I dot[p1, #] g5 &},
  {"eps(e,gamma,p1,l) -> -(i M^2/2) eslash g5", epsG2[#, p1, l] &, -I MM^2/2 slash[#] . g5 &},
  {"eps(e,gamma,p1,l) g5 -> -i(M^2/2-2m^2) eslash - 2i m e.p1", epsG2[#, p1, l] . g5 &,
     -I (MM^2/2 - 2 m^2) slash[#] - 2 I m dot[p1, #] one &},
  {"Gordon: (2m) eslash -> (p1+l1).e + i sigma(e,l)", 2 m slash[#] &, dot[p1 + l1, #] one + I sigab[#, l] &}};
Do[
  k = kin[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5], rc, "forward"];
  With[{l = k["l"], l1 = k["l1"], p1 = k["p1"], m = k["m"]},
    L = slash[l1] + m one; R = slash[p1] + m one; pols = nullPols[l, 6];
    Print["   M = ", MM];
    Do[Print["     ", rl[[1]], "   residual ",
        fmt[Max[Abs[Flatten[Table[L . (rl[[2]][e] - rl[[3]][e]) . R, {e, pols}]]]]],
        "   scale ", fmt[Max[Abs[Flatten[Table[L . rl[[2]][e] . R, {e, pols}]]]]]],
      {rl, rulesA[p1, l, l1, m, nN[MM]]}]],
  {MM, {10, 100}}];

(* =====================================================================================
   Vertex cd:  ubar(p4) . V4^(mu)(cd) . P2     left (p4slash + m) = sum over u(p4) ubar(p4), right P2
   ===================================================================================== *)
Print["--- Vertex cd ---"];
basisCD[J_, p3_, p4_, MM_] := Module[{D, q3, q4},
  D = {one &, slash[p3]/MM &, g5 &, slash[p3] . g5/MM &};
  q3[e_] := dot[p3, e]/MM; q4[e_] := dot[p4, e]/MM;
  Join[
    Flatten[Table[With[{i = i, d = d}, (q3[#]^i q4[#]^(J - i) d[#]) &], {i, 0, J}, {d, D}]],
    If[J >= 1, Flatten[Table[With[{i = i, d = d}, (q3[#]^i q4[#]^(J - 1 - i) slash[#] . d[#]) &], {i, 0, J - 1}, {d, D}]], {}]]];

checkVertexCD[MM_, J_, cth_] := Module[{k, l, l2, p3, p4, m, L, R, pols, bas, extras, ib, ie, q3},
  k = kin[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5], rc, cth];
  l = k["l"]; l2 = k["l2"]; p3 = k["p3"]; p4 = k["p4"]; m = k["m"];
  L = slash[p4] + m one; R = slash[l2] + m one;
  pols = nullPols[l, 2 J + 4];
  bas = basisCD[J, p3, p4, MM];
  q3[e_] := dot[p3, e]/MM;
  extras = If[J == 0,
    {slash[l]/MM &, slash[l] . g5/MM &, slash[p4] . slash[p3]/MM^2 &, sigab[p3, l]/MM^2 &,
     epsG2[p3, p4, l]/MM^3 &, epsG2[p3, p4, l] . g5/MM^3 &},
    {
      q3[#]^(J - 1) epsV[#, p3, p4, l] one/MM^3 &, q3[#]^(J - 1) epsV[#, p3, p4, l] g5/MM^3 &,
      q3[#]^(J - 1) epsV[#, p3, p4, l] slash[p3]/MM^4 &,
      q3[#]^(J - 1) epsG2[#, p3, l]/MM^2 &, q3[#]^(J - 1) epsG2[#, p4, l]/MM^2 &, q3[#]^(J - 1) epsG2[#, p3, p4]/MM^2 &,
      q3[#]^(J - 1) epsG2[#, p3, l] . g5/MM^2 &, q3[#]^(J - 1) epsG2[#, p3, p4] . slash[p3]/MM^3 &,
      q3[#]^(J - 1) sigab[#, l]/MM &, q3[#]^(J - 1) slash[p3] . slash[#] &, q3[#]^(J - 1) dot[l2, #] one/MM &,
      q3[#]^(J - 1) slash[#] . slash[l] . slash[p3]/MM^2 &}];
  ib = image[L, R, pols, bas]; ie = image[L, R, pols, extras];
  {MM, J, If[cth === "forward", "t=0", "t!=0"], Length[bas], 4 (2 J + 1), rank[ib], rank[Join[ib, ie]],
   MatrixRank[L, Tolerance -> 10^-30], MatrixRank[R, Tolerance -> 10^-30]}
];
Print["  columns: M, J, kinematics, #basis, 4(2J+1), rank(basis images), rank(basis+extras), rank(p4slash+m), rank P2"];
Do[Print["  ", checkVertexCD[MM, J, cth]], {cth, {"forward", nN[3/10 + I/7]}}, {MM, {10, 100}}, {J, 0, 3}];

(* coefficients of the eps-structures in the cd basis, J = 1: are they O(1) when everything is normalised by M? *)
Print["  eps-structures at cd, J=1, expressed in the 12-element basis: max |coefficient| (all momenta / M):"];
Do[
  k = kin[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5], rc, cth];
  With[{l = k["l"], l2 = k["l2"], p3 = k["p3"], p4 = k["p4"], m = k["m"]},
    L = slash[p4] + m one; R = slash[l2] + m one; pols = nullPols[l, 6];
    ib = image[L, R, pols, basisCD[1, p3, p4, nN[MM]]];
    Print["   M=", MM, " ", If[cth === "forward", "t=0 ", "t!=0"], " : ",
      Table[fmt[Max[Abs[LeastSquares[Transpose[ib], First@image[L, R, pols, {f}]]]]],
        {f, {epsV[#, p3, p4, l] one/MM^3 &, epsG2[#, p3, l]/MM^2 &, epsG2[#, p4, l]/MM^2 &, epsG2[#, p3, p4]/MM^2 &}}]]],
  {cth, {"forward", nN[3/10 + I/7]}}, {MM, {10, 100, 1000}}];

(* ---------- sub-vertices of V4 (note line 247) ---------- *)
Print["--- Channels of V4(cd) ---"];
Do[
  k = kin[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5], rc, "forward"];
  With[{l = k["l"], l2 = k["l2"], p3 = k["p3"], p4 = k["p4"], m = k["m"]},
    Module[{l3 = l + p4, P2 = slash[l + p4 + p3] + m one, P3, L4 = slash[p4] + m one, D3, cS = rc, cP = rc, v, w, Vc, r1, r2, r3, pols, ib, ie},
      P3 = slash[l3] + m one; D3 = dot[l3, l3] - m^2;
      (* (i) t-channel: (l3slash + m)(cS + cP g5) P2 = [2 m cS - p3slash (cS + cP g5)] P2, exact for any z *)
      r1 = Max@Abs@Flatten[P3 . (cS one + cP g5) . P2 - (2 m cS one - slash[p3] . (cS one + cP g5)) . P2];
      (* (ii) off-shell propagator rule: l3slash P3 = m P3 + D3 *)
      r2 = Max@Abs@Flatten[slash[l3] . P3 - (m P3 + D3 one)];
      (* (iii) u-channel vertex c_u between ubar(p4) and P2: general 8-element vertex -> cS + cP g5 *)
      v = Table[rc, 4]; w = Table[rc, 4];
      Vc = Sum[v[[i]] {one, slash[p4], slash[l2], slash[p4] . slash[l2]}[[i]], {i, 4}] +
           Sum[w[[i]] {one, slash[p4], slash[l2], slash[p4] . slash[l2]}[[i]] . g5, {i, 4}];
      r3 = Max@Abs@Flatten[L4 . Vc . P2 - L4 . ((v[[1]] + m (v[[2]] + v[[3]]) + m^2 v[[4]]) one
                                         + (w[[1]] + m (w[[2]] - w[[3]]) - m^2 w[[4]]) g5) . P2];
      Print["  M=", MM, ": D3=", cfmt[D3], "  (i) t-channel identity ", fmt[r1], "  (ii) l3slash P3 - m P3 - D3 ", fmt[r2],
        "  (iii) c_u -> cS+cP g5 ", fmt[r3]];
      (* (iv) U_3 at d_u (scalars X, phi(p3), S(l+p3)): rank of {(p3.e)^J, ((l+p3).e)^J, (p4.e)(p3.e)^(J-1)...} images *)
      pols = nullPols[l, 8];
      Print["      (iv) U3 count, J=1,2,3: rank of {(p3.e)^J, ((l+p3).e)^J, ((2l+p3).e)^J} = ",
        Table[MatrixRank[Table[Table[f[e], {e, pols}], {f, {dot[p3, #]^J &, dot[l + p3, #]^J &, dot[2 l + p3, #]^J &}}], Tolerance -> 10^-30], {J, 1, 3}]];
      (* (v) d_t at the D3 = 0 pole: on-shell vertex-a type count with carrier p4 (needs D3=0: solve for z) *)
    ]],
  {MM, {10, 100}}];

(* (v) d_t on the Box_1 pole D3(z) = 0: ubar(p4) V^(mu)(d_t) P3, P3 on shell -> 4 structures for J >= 1 *)
Print["  (v) d_t at the D3 = 0 pole (z = root of D3(z)):"];
Do[
  Module[{zs, k, l, p4, m, P3, L4, pols, bas, ext, ib, ie, D3z},
    D3z[zv_?NumericQ] := Module[{kk = kin[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5], zv, "forward"]},
      dot[kk["l"] + kk["p4"], kk["l"] + kk["p4"]] - kk["m"]^2];
    zs = zz /. FindRoot[D3z[zz] == 0, {zz, nN[1/10 + I/10]}, WorkingPrecision -> prec, AccuracyGoal -> 40, PrecisionGoal -> 40, MaxIterations -> 200];
    k = kin[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5], zs, "forward"];
    l = k["l"]; p4 = k["p4"]; m = k["m"];
    P3 = slash[l + p4] + m one; L4 = slash[p4] + m one;
    Do[
      pols = nullPols[l, 2 J + 4];
      bas = basisA[J, p4, nN[MM]];
      ext = If[J == 0, {slash[l] &, sigab[p4, l] &}, {sigab[#, l] (dot[p4, #])^(J - 1) &, epsG2[#, p4, l] (dot[p4, #])^(J - 1) &, dot[l + 2 p4, #]^J one &}];
      ib = image[L4, P3, pols, bas]; ie = image[L4, P3, pols, ext];
      Print["      M=", MM, " z*=", cfmt[zs], " D3(z*)=", fmt[dot[l + p4, l + p4] - m^2], "  J=", J,
        ": #basis ", Length[bas], ", rank ", rank[ib], ", rank with extras ", rank[Join[ib, ie]]],
      {J, 0, 2}]],
  {MM, {10, 100}}];


(* (vi) the t-channel pole-numerator table of the text, J = 1 and J = 2, at a random z *)
Print["  (vi) t-channel pole-numerator table (ubar(p4)-side projector, P2 on the right):"];
Do[
  k = kin[nN[MM], nN[3], nN[1], nN[7/10], nN[1/5], rc, "forward"];
  With[{l = k["l"], l2 = k["l2"], p3 = k["p3"], p4 = k["p4"], m = k["m"]},
    Module[{L4 = slash[p4] + m one, P2 = slash[l2] + m one, tV = rc, tS = rc, tA = rc, tP = rc, cS = rc, cP = rc, pols, lhs, rhs, X, Dt, h4, res},
      pols = nullPols[l, 8];
      X = 2 m cS one - slash[p3] . (cS one + cP g5);
      res = Max@Table[
        h4 = dot[p4, e]/nN[MM];
        Dt = (tV slash[e] + tS h4 one + (tA slash[e] + tP h4 one) . g5) h4^(J - 1);
        lhs = L4 . Dt . X . P2;
        rhs = L4 . (h4^(J - 1) (2 m tV cS slash[e] + (-tV cS + tA cP) slash[e] . slash[p3] + 2 m tA cS slash[e] . g5 +
               (-tV cP + tA cS) slash[e] . slash[p3] . g5 + h4 (2 m tS cS one + (-tS cS + tP cP) slash[p3] + 2 m tP cS g5 +
               (-tS cP + tP cS) slash[p3] . g5))) . P2;
        Max[Abs[Flatten[lhs - rhs]]], {e, pols}, {J, 1, 2}];
      Print["      M=", MM, ": max residual over J=1,2 and 8 polarisations ", fmt[res]]]],
  {MM, {10, 100}}];

Print["==== done ===="];
