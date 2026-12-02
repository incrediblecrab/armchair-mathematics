```python
from math import comb, factorial, gcd
from time import monotonic

R = 100
start = monotonic()
binom = [[comb(n, j) for j in range(n + 1)] for n in range(R)]
fac = [factorial(n) for n in range(R + 1)]

def gammas(m):
    c, T, out = [1], [[1]], [None]
    for r in range(1, R + 1):
        a = 1 + (r - 1)*m
        c = [a*v + w for v, w in zip(c + [0], [0] + c)]
        S = [0]*r
        for k, row in enumerate(T):
            b = c[k]
            for i, v in enumerate(row):
                S[i] += b*v
        # T_k(x)=x^k T_k(1/x), so the jump-weight recurrence gives
        # (1-x)H_r = S(x)-x^r S(1/x), where S=sum_{k<r} c(r,k)T_k.
        H = [S[0]]
        for i in range(1, r):
            H.append(H[-1] + S[i] - S[r-i])
        assert H == H[::-1] and H[0] == c[0]
        T.append([v-w for v, w in zip(H, S)])
        G = []
        for i in range((r-1)//2 + 1):
            v = H[i]
            G.append(v)
            for j, b in enumerate(binom[r-1-2*i]):
                H[i+j] -= b*v
        assert not any(H)
        out.append(tuple(G))
    return out

values = [None] + [gammas(m) for m in range(1, R+2)]
assert values[1][7] == (5040, 147518, 416724, 85680)
assert values[3][6] == (58240, 684916, 670888)
print("Exact recurrence tables ready:", round(monotonic()-start, 1), flush=True)

def differences(r):
    # deg_m G_r <= r-1: c(j,k) has degree <= j-k, and the
    # last positive-rank step to corank zero has degree j-1.
    A = [values[m][r] for m in range(1, r+2)]
    D = []
    while len(A) > 1:
        D.append(A[0])
        A = [tuple(y-x for x,y in zip(u,v)) for u,v in zip(A,A[1:])]
    assert not any(A[0])
    return D

def power_rows(D, M):
    # Horner conversion from binom(m-1,h) to powers of z=m-M.
    n = len(D)-1
    B = [list(D[-1])]
    for h in range(n-1, -1, -1):
        a, c = M-1-h, fac[n]//fac[h]
        B = ([[a*v+c*w for v,w in zip(B[0],D[h])]]
             + [[u+a*v for u,v in zip(lo,hi)] for lo,hi in zip(B,B[1:])]
             + [B[-1]])
    assert B[0] == [fac[n]*v for v in values[M][n+1]]
    assert list(map(sum, zip(*B))) == [fac[n]*v for v in values[M+1][n+1]]
    return [tuple(v//fac[n] for v in row) for row in B] if all(
        v % fac[n] == 0 for row in B for v in row
    ) else (_ for _ in ()).throw(ArithmeticError("nonintegral interpolation"))

def separators(B, r):
    # At t=0 and at the leading t coefficient, check positivity for all z>=0.
    if min(B[0][0], B[0][-1]) <= 0 or any(min(b[0], b[-1]) < 0 for b in B):
        return None
    d = (r-1)//2
    sep, s = [], -1
    # Try the highest z coefficient first to reject unsuitable points cheaply.
    rows = [B[0]] + list(reversed(B[1:]))
    for e in range(-r-3, 18):
        for j in range(12, 24):
            p, q = j << max(e, 0), 12 << max(-e, 0)
            h = gcd(p, q)
            p, q = p//h, q//h
            w = tuple((-p)**i*q**(d-i) for i in range(d+1))
            if s*sum(x*y for x,y in zip(rows[0],w)) <= 0:
                continue
            if any(s*sum(x*y for x,y in zip(b,w)) < 0 for b in rows[1:]):
                continue
            sep.append((-p,q))
            if len(sep) == d-1:
                return sep
            s = -s
    return None

groups, unresolved = {}, []
for r in range(6, R+1):
    D = differences(r)
    for M in (1, 3, 6, 12):
        B = power_rows(D, M)
        sep = separators(B, r)
        if sep is not None:
            break
    else:
        unresolved.append(r)
        continue
    for m in range(1, M):
        g = values[m][r]
        if separators([g],r) is None:
            import sympy as sp
            t = sp.Symbol("t")
            P = sp.Poly.from_list(g[::-1], gens=t, domain=sp.ZZ)
            intervals = P.intervals(sup=0)
            if sum(n for _, n in intervals) != P.degree():
                print("CANDIDATE", r, m, "G ascending", g,
                      "all real intervals", P.intervals(), flush=True)
                raise SystemExit
    groups.setdefault(M, []).append(r)
    if r in (6, 8, 20, 40, 60, 80, 100):
        print("r", r, "all real m >=", M,
              "separators", sep if r <= 8 else len(sep),
              "elapsed", round(monotonic()-start, 1), flush=True)
    if r == 6:
        print("4 G_6(M+z,-1/2), coefficients ascending:",
              [4*b[0]-2*b[1]+b[2] for b in B], flush=True)
print("Ranks by certified real-ray threshold:", groups)
print("All positive integer orders covered at each listed rank. Unresolved:", unresolved)
```
