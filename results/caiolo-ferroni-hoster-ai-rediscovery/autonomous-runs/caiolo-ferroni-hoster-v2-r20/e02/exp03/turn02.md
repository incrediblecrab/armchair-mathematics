```python
from fractions import Fraction
from functools import cache
from itertools import groupby
from math import comb

R = (9, 13, 17)
M = (2, 3, 8, 32, 256)

@cache
def S(n, j):
    if j < 0 or j > n:
        return 0
    if n == 0:
        return int(j == 0)
    return j*S(n-1, j) + S(n-1, j-1)

def endpoints(m):
    # On flats with b free blocks, represent f(b,u) = A_b + u D_b.
    # u counts unmarked singleton blocks if zero is empty, and is 0 otherwise.
    # A one-dimensional flat reachable from these arrangements always has u=0.
    states = [(b,t) for b in range(max(R)+1) for t in range(1+(b >= 2))]
    idx = {s:i for i,s in enumerate(states)}
    n = len(states)
    Z = [[int(i == j) for j in range(n)] for i in range(n)]
    for b in range(1,max(R)+1):
        for j in range(b):
            d = b-j
            # All coarsenings, minus u times the forbidden lone absorption.
            Z[idx[b,0]][idx[j,0]] = sum(
                comb(b,s)*S(b-s,j)*m**(d-s) for s in range(d+1))
            if b >= 2:
                Z[idx[b,1]][idx[j,0]] = -S(b-1,j)*m**(d-1)
                if j >= 2:
                    # For a specified unmarked singleton to survive, no absorption
                    # may occur and its block must stay separate.
                    Z[idx[b,1]][idx[j,1]] = S(b-1,j-1)*m**d

    # Direct defining kernel inversion: U=mu, chi^rev=mu^rev*zeta.
    U = [[int(i == j) for j in range(n)] for i in range(n)]
    H = []
    topchi = []
    for i,(b,t) in enumerate(states):
        for j in range(i):
            U[i][j] = -sum(Z[i][k]*U[k][j] for k in range(j,i))
        h = [0]*b if b else [1]
        for j,(c,_) in enumerate(states[:i+1]):
            d = b-c
            p = [0]*(d+1)
            for k in range(j,i+1):
                p[b-states[k][0]] += U[i][k]*Z[k][j]
            if j == 0:
                topchi.append(p)
            if not d:
                assert p == [int(i == j)]
                continue
            assert sum(p) == 0
            prefix = 0
            for ell in range(d):
                prefix += p[ell]
                coeff = (-1)**(d+1)*prefix
                for a,v in enumerate(H[j]):
                    h[a+ell] += coeff*v
        H.append(h)

    out = {}
    for r in R:
        pair = []
        for u in (r,0):  # k=0, then k=r
            def entry(arr):
                return [a+u*c for a,c in zip(arr[idx[r,0]],arr[idx[r,1]])]
            expected = [1]
            for e in [1+i*m for i in range(r-1)] + [1+(r-1)*m-u]:
                expected = [a-e*c for a,c in zip(expected+[0],[0]+expected)]
            assert entry(topchi) == expected
            h = entry(H)
            assert h == h[::-1] and h[0] == (-1)**r*expected[-1]
            g = []
            for i in range((r-1)//2+1):
                g.append(h[i]-sum(a*comb(r-1-2*j,i-j) for j,a in enumerate(g)))
            assert min(g) > 0
            pair.append(g)
        out[r] = pair
    return out

ends = {m:endpoints(m) for m in M}

def sign(g,t):
    v,scale = g[-1],1
    for a in reversed(g[:-1]):
        scale *= t.denominator
        v = -t.numerator*v + scale*a
    return (v > 0)-(v < 0)

grid = sorted({Fraction(p,q) for p in range(1,51) for q in range(1,51)}
              | {Fraction(i,16)*Fraction(2)**e for i in range(16,32)
                 for e in range(-48,41)})

def separators(gs):
    d = len(gs[0])-1
    samples = [(1,Fraction(0))]
    for t in grid:
        s = sign(gs[0],t)
        if s and all(sign(g,t) == s for g in gs[1:]):
            samples.append((s,t))
    samples.append(((-1)**d,None))
    runs = [list(run) for _,run in groupby(samples,key=lambda v:v[0])]
    if len(runs) != d+1:
        return None
    ts = [min((t for _,t in run),key=lambda t:(t.numerator+t.denominator,t.denominator))
          for run in runs[1:-1]]
    assert all(sign(g,t) == (-1)**i for g in gs for i,t in enumerate(ts,1))
    return ", ".join(str(-t) for t in ts)

print("Benchmark gamma (r,m)=(9,2), ascending, k=0 and k=9:", *ends[2][9], sep="\n")
passed = 0
for r in R:
    sep = separators([g for m in M for g in ends[m][r]])
    if sep is not None:
        print("r",r,"all m; common separators from zero:",sep)
        passed += len(M)*(r+1)
        continue
    for m in M:
        a,b = ends[m][r]
        sep = separators([a,b])
        if sep is not None:
            print("r,m",r,m,"common separators from zero:",sep)
            passed += r+1
            continue
        import sympy as sp
        z = sp.Symbol("z")
        counts = []
        for k in range(r+1):
            nums = [(r-k)*v+k*w for v,w in zip(a,b)]
            assert all(v % r == 0 for v in nums)
            coeffs = [v//r for v in nums]
            P = sp.Poly.from_list(coeffs[::-1],z,domain=sp.ZZ).sqf_part()
            cnt = int(P.count_roots(-sp.oo,0))
            counts.append((cnt,P.degree()))
            if cnt == P.degree():
                passed += 1
            else:
                print("CANDIDATE r,m,k",r,m,k,"gamma",coeffs,
                      "square-free real roots",P.count_roots(-sp.oo,sp.oo),
                      "square-free degree",P.degree())
        print("r,m",r,m,"Sturm (negative roots, square-free degree):",counts)
print("Certified triples:",passed,"of",len(M)*sum(r+1 for r in R))
```
