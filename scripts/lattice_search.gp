\\ Certified p-adic lattice search for rational points of bounded height on a curve X in P^(g-1).
\\ Globals set by the driver: F (vector of homogeneous integer polynomials), vars, g.
\\ Height = sup-norm of the primitive integer representative.
\\
\\ Completeness argument (the paper's appendix, proof of the height-bound proposition): if at every F_p-solution of F = 0 the Jacobian has rank g-2, then
\\ every solution mod p^n has exactly p lifts to each next level, the solutions mod p^(2n) lying over a
\\ given solution P0 mod p^n are  A + s*(Bq - A),  s mod p^n  (first-order Taylor), and so every primitive
\\ integer solution v reducing to P0 lies in  L = Z*A + Z*(Bq-A) + p^(2n) Z^g.
\\ All v in L with |v|_2^2 <= g*B^2 are found by a Fincke-Pohst enumeration of v = sum x_i b_i over an
\\ LLL-reduced basis b_i of L, in exact rational arithmetic (fpenum below).

setupcurve() =
{
  my(JF = matrix(#F, g, i, j, deriv(F[i], vars[j])), a = "");
  for (i = 1, g, a = Str(a, if (i > 1, ",", ""), vars[i]));
  eval(Str("FF(", a, ")=", F));
  eval(Str("JJ(", a, ")=", JF));
}

\\ all F_p-solutions, normalised so that the first nonzero coordinate is 1; error if one is not smooth
ptsmodp(p) =
{
  my(L = List(), c, J);
  forvec (u = vector(g, i, [0, p-1]),
    c = 0; for (i = 1, g, if (u[i], c = i; break));
    if (!c || u[c] != 1, next);
    if ((call(FF, u) % p) != 0, next);
    J = Mod(call(JJ, u), p);
    if (matrank(J) != g-2, error("solution ", u, " mod ", p, " is not a smooth point: choose another prime"));
    listput(L, [u, c]));
  Vec(L);
}

\\ P solves F = 0 mod pk, P[c] = 1.  Returns [x0, k, idx]: the lifts mod pk*p are P + pk*(x0 + s*k), s mod p.
liftdata(P, pk, p, c) =
{
  my(Fv = call(FF, P) / pk, idx = select(i -> i != c, [1..g]), Jm, K, x0);
  if (denominator(Fv) != 1, error("not a solution mod ", pk));
  Jm = Mod(vecextract(call(JJ, P), idx), p);
  K = matker(Jm);
  if (#K != 1, error("kernel of dimension ", #K));
  x0 = matinverseimage(Jm, Mod(-Fv~, p));
  if (#x0 == 0, error("no lift: inconsistent system"));
  [lift(x0), lift(K[,1]), idx];
}
onelift(P, pk, p, c, s) =
{
  my(d = liftdata(P, pk, p, c), w = (d[1] + s*d[2]) % p, Q = P);
  for (j = 1, g-1, Q[d[3][j]] += pk * w[j]);
  Q;
}

\\ Exact enumeration (Fincke-Pohst with rational arithmetic) of the PRIMITIVE coefficient vectors x with
\\ |L x|_2^2 <= R2, where L is an LLL-reduced basis of the lattice.
\\ qfgaussred writes the Gram form as  sum_i q_ii (x_i + sum_{j>i} q_ij x_j)^2  exactly over Q.
\\ A primitive integer vector v of the lattice has primitive x (the lattice is inside Z^g), so when
\\ x_2 = ... = x_n = 0 only x_1 = 1 is needed; this removes the multiples of a short vector.
\\ Each v is tested on the spot (height <= B, F(v) = 0); solutions go to the global list `found'.
testvec(v) =
{
  ntest++;
  if (content(v) != 1 || vecmax(abs(v)) > Bht || call(FF, v) != 0, return);
  for (i = 1, g, if (v[i], if (v[i] < 0, v = -v); break));
  listput(found, v);
}
fpenum(i, x, T) =
{
  my(U = 0, S, r, lo, hi, n = #x, y);
  for (j = i+1, n, U += fpQ[i,j] * x[j]);
  S = T / fpQ[i,i];
  if (i == 1 && vecmax(abs(x)) == 0,
    if (1 <= S, testvec((fpL[,1])~));
    return);
  r = sqrtint(floor(S)) + 1;
  lo = ceil(-U - r); hi = floor(-U + r);
  for (xi = lo, hi,
    if ((xi + U)^2 > S, next);
    y = x; y[i] = xi;
    if (i == 1,
      if (content(y) == 1, testvec((fpL * y~)~)),
      fpenum(i-1, y, T - fpQ[i,i] * (xi + U)^2)));
}

\\ Lattice of the class of P (a solution mod pk = p^m, P[c] = 1): returns an upper bound for the number of
\\ coefficient vectors the enumeration will visit, and sets the globals fpL, fpQ.
classlattice(P, pk, p, c, R2) =
{
  my(A = onelift(P, pk, p, c, 0), Bq = onelift(P, pk, p, c, 1), q = pk * p, p2 = pk^2, H, est = 1, n);
  while (q < p2, A = onelift(A, q, p, c, 0); Bq = onelift(Bq, q, p, c, 0); q *= p);
  H = mathnfmodid(matconcat([A~, (Bq - A)~]), p2);
  fpL = H * qflll(H); n = #fpL;
  \\ LLL is used for efficiency only; check that fpL is a basis of the same lattice (index p^(m(2g-3)))
  if (n != g || abs(matdet(fpL)) != matdet(H) || matdet(H) != pk^(2*g-3), error("lattice basis check failed"));
  fpQ = qfgaussred(fpL~ * fpL);
  for (i = 2, n, est *= 1 + 2 * (sqrtint(floor(R2 / fpQ[i,i])) + 1));
  if (est <= 3^(n-1), 1, est * (1 + 2 * (sqrtint(floor(R2 / fpQ[1,1])) + 1)));
}

\\ main: all rational points of height <= B.
\\ Classes mod p^n are used; a class whose lattice would need more than thr enumeration steps is split into
\\ its p subclasses mod p^(n+1), and so on (this only happens near rational points of small height).
\\ Returns [points, #classes used, #vectors tested, maximal depth].
search(p, n, B, thr = 20000) =
{
  my(P1 = ptsmodp(p), pn = p^n, R2 = g * B^2, ncl = 0, maxdepth = n);
  my(stack, P, c, pk, d, w, Q, est, split);
  found = List(); ntest = 0; Bht = B;
  for (i0 = 1, #P1,
    stack = List([[P1[i0][1], p]]); c = P1[i0][2];
    while (#stack,
      [P, pk] = stack[#stack]; listpop(stack);
      split = (pk < pn);
      if (!split,
        est = classlattice(P, pk, p, c, R2);
        split = (est > thr));
      if (split,
        d = liftdata(P, pk, p, c);
        for (s = 0, p-1,
          w = (d[1] + s*d[2]) % p; Q = P;
          for (j = 1, g-1, Q[d[3][j]] += pk * w[j]);
          listput(stack, [Q, pk*p]));
        next);
      ncl++; maxdepth = max(maxdepth, logint(pk, p));
      fpenum(#fpL, vector(#fpL), R2)));
  [Set(Vec(found)), ncl, ntest, maxdepth];
}
