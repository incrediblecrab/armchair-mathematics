```python
from fractions import Fraction
from math import comb, cos, pi, gcd, prod

def gauss(n, Q):
    B = [[0]*(n+1) for _ in range(n+1)]
    B[0][0] = 1
    for k in range(1,n+1):
        B[k][0] = 1
        for j in range(1,k+1):
            B[k][j] = B[k-1][j-1] + Q**j*B[k-1][j]
    return B

def gam(h):
    n = len(h)-1
    rem, g = h[:], []
    for i in range(n//2+1):
        a = rem[i]
        g.append(a)
        for j in range(n-2*i+1):
            rem[i+j] -= a*comb(n-2*i,j)
    assert not any(rem)
    return g

def polys(q, Q, N=15):
    B = gauss(N,Q)
    h, g, M = [[1]], [[1]], {}
    for n in range(1,N+1):
        # Theorem 4.1 on the rank-n subspace lattice, grouped at the last
        # proper flat; every rank-j flat has upper Mobius magnitude Q^C(n-j,2).
        hn = [Q**comb(n,2)] + [0]*(n-1)
        for j in range(n-1):
            w = B[n][j]*Q**comb(n-j,2)
            for i, a in enumerate(h[j]):
                for b in range(1,n-j):
                    hn[i+b] += a*w
        h.append(hn)
        g.append(gam(hn))
        z = [a*q**n for a in g[n]]
        z += [0]*(1+n//2-len(z))
        # Two blocks in W H = Y (infinite flats, affine flats). Denote by
        # f_i,h_i the augmented and ordinary DUAL functions on dimension i
        # subspace lattices. The correction for crossing from an infinite
        # i-flat to an affine k-direction, summed over i and negated, is
        # sum_i [k,i]_Q f_i (-1)^(k-i)[k+2-i]_x = delta_{0k} + x h_k.
        # This gives H_M=(1+x)q^n h_n+x sum_{0<k<n} A_{n,k}h_k h_{n-k}.
        for k in range(1,n):
            # A_{n,k}=sum_{dim W=k} q^(n-dim_q(W intersect F_q^n)).
            # Expand q^(-s) by the Gaussian binomial theorem / subspace
            # Mobius inversion. The [n,l]_q denominator cancels.
            A = sum((-1)**l*q**(n-l)*prod(q**i-1 for i in range(n-l+1,n+1))*
                    B[n-l][k-l] for l in range(k+1))
            for i,a in enumerate(g[k]):
                for j,b in enumerate(g[n-k]):
                    z[1+i+j] += A*a*b
        M[n] = z
    return M

def ev(g,v):
    # Positive-denominator clearing of G(-v).
    a,b = v.numerator,v.denominator
    z,p = g[-1],1
    for c in reversed(g[:-1]):
        p *= b
        z = -a*z + p*c
    return z

def newton_certificate(vals):
    # All arguments Q-Q0 we need are nonnegative integers.
    initial = vals[0]
    deg = -1
    for i in range(len(vals)):
        if vals[0] < 0:
            return False, i
        if vals[0]:
            deg = i
        vals = [b-a for a,b in zip(vals,vals[1:])]
    return initial > 0, deg

def prim(p):
    while p and p[-1] == 0:
        p.pop()
    d = gcd(*p)
    return [v//d for v in p]

def sturm(g):
    import sympy as sp
    x = sp.Symbol("x")
    a = prim(g[:])
    b = prim([i*a[i] for i in range(1,len(a))])
    S = [a]
    while b:
        S.append(b)
        bp = b if b[-1] > 0 else [-v for v in b]
        c = a
        while len(c) >= len(bp):
            lc, off = c[-1], len(c)-len(bp)
            c = [v*bp[-1] for v in c]
            for j,v in enumerate(bp):
                c[off+j] -= lc*v
            c = prim(c)
        a,b = b,[-v for v in c]
    if len(S[-1]) > 1:
        f = sp.Poly.from_list(g[::-1],x,domain="ZZ").sqf_part()
        return sturm([int(v) for v in f.all_coeffs()[::-1]])
    def V(u):
        s = [a>0 for a in u if a]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return len(S[0])-1, tuple(V(row) for row in [
        [p[-1]*(-1)**(len(p)-1) for p in S], [p[0] for p in S], [p[-1] for p in S]])

# Check the independent simplified formula against previous labeled/inversion outputs.
assert polys(2,4,6)[4] == [8*v for v in (8192,25544,3875)]
assert polys(2,4,6)[6] == [32*v for v in (2147483648,11725722624,7930382328,513205375)]
assert polys(3,9,2)[2] == [81,66]
print("block formula matches reference values", flush=True)

ns = range(4,16)
# Suggested by the large-Q limiting polynomial v P'_{n+1}(v),
# P_{n+1}(v)=sum_j binom(n-j,j)(-v)^j. Cosines only choose rational
# test points; every subsequent evaluation and certificate is integral.
seps = {n: [Fraction(1,8)] +
        [Fraction(1/(4*cos(pi*j/(n+1))**2)).limit_denominator(64)
         for j in range(2,n//2)] for n in ns}

for q in (2,3):
    left = set(ns)
    cut = {}
    for m0 in (12,16,20,24,32):
        if not left:
            break
        Q0 = q**m0
        # Each A_{n,k} has degree <= k(n-k) in Q; h_k and each of
        # its gamma coefficients have degree <= C(k,2). Consequently
        # G_M(-Qv) has degree <= C(n,2)+floor(n/2), not an extrapolation.
        dat = {n: [] for n in left}
        for l in range(max(comb(n,2)+n//2 for n in left)+1):
            Q = Q0+l
            M = polys(q,Q,max(left))
            for n in left:
                if l <= comb(n,2)+n//2:
                    g = M[n]
                    dat[n].append([g[0],g[-1]] + [
                        (-1)**j*ev(g, Q*v)*((Q*v).denominator and
                         (v.denominator//(Q*v).denominator)**(len(g)-1))
                        for j,v in enumerate(seps[n],1)])
        for n in sorted(left):
            checks = [newton_certificate(list(y)) for y in zip(*dat[n])]
            if all(ok for ok,_ in checks):
                cut[n] = m0
                print("Newton PASS (r,q,m0)", (n+1,q,m0), "degrees",
                      [a for _,a in checks], "separators -Q times",
                      [str(v) for v in seps[n]], flush=True)
            else:
                print("no Newton certificate", (n+1,q,m0), checks, flush=True)
        left -= cut.keys()
    print("uncertified infinite tails for q", q, sorted(n+1 for n in left), flush=True)
    ct,bad = 0,[]
    for m in range(2,max(cut.values(),default=13)):
        M = polys(q,q**m)
        for n,m0 in sorted(cut.items()):
            if m < m0:
                g = M[n]
                deg,V = sturm(g)
                ct += 1
                if V[0]-V[1] != deg:
                    bad.append((n+1,q,m,deg,V,g))
                assert g[0] > 0
    print("finite prefixes", q, "Sturm cases", ct, "failures", bad, flush=True)
```
