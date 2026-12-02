```python
from math import comb, gcd
from functools import cache, reduce
from itertools import accumulate
import sympy as sp

z = sp.Symbol("z")

def gamma_one_line(n, s):
    t, r = n-s, n-3
    def rk(a, b):
        return a+b-3+min(3, min(2, s-a)+t-b)
    flats = [(a,b,rk(a,b)) for a in range(s+1) for b in range(t+1)
             if (a == s or rk(a+1,b) > rk(a,b))
             and (b == t or rk(a,b+1) > rk(a,b))]
    flats.sort(key=lambda f: -f[2])
    H = {}
    for a,b,k in flats:
        m = r-k
        if not m:
            H[a,b] = [1]
            continue
        diff = [0]*(m+2)
        for A,B,h in flats:
            if h <= k:
                break
            if A < a or B < b:
                continue
            d = h-k
            c = (-1 if d%2 == 0 else 1)*comb(s-a,A-a)*comb(t-b,B-b)
            for i,v in enumerate(H[A,B]):
                diff[i] += c*v
                diff[i+d+1] -= c*v
        p = list(accumulate(diff))[:m+1]
        p[m] += (-1)**m
        assert p.pop() == 0 and p == p[::-1]
        H[a,b] = p
    [(a,b,k)] = [f for f in flats if f[2] == 0]
    p, g = H[a,b][:], []
    for i in range((r-1)//2+1):
        v = p[i]
        g.append(v)
        for j in range(r-2*i):
            p[i+j] -= v*comb(r-1-2*i,j)
    assert not any(p)
    return tuple(g)

def primitive(p):
    d = reduce(gcd, p, 0)
    return tuple(v//d for v in p) if d else tuple(p)

@cache
def isolate(p):
    f = sp.Poly.from_list(list(reversed(p)), gens=z, domain=sp.ZZ)
    return tuple((a,b,m) for (a,b),m in f.intervals(eps=sp.Rational(1,10**18)))

def separators(polys):
    roots = []
    for s,p in polys.items():
        p = primitive(p)
        if p[0] <= 0 or p[-1] <= 0:
            return False, ("endpoint sign",s,p[0],p[-1])
        rr = isolate(p)
        if len(rr) != len(p)-1 or any(m != 1 or b >= 0 for a,b,m in rr):
            return False, ("root count",s,len(rr),len(p)-1)
        roots.append((s,rr))
    sep = []
    for i in range(len(p)-2):
        hi, s1 = max((rr[i][1],s) for s,rr in roots)
        lo, s2 = min((rr[i+1][0],s) for s,rr in roots)
        if hi >= lo:
            return False, ("gap",i,s1,s2,str(hi),str(lo))
        sep.append(sp.Rational(hi+lo,2))
    return True, sep

for n in range(6,25):
    C = comb(n,2)
    g = {s:gamma_one_line(n,s) for s in range(2,n)}
    P = g[2]
    assert P[0] == comb(n-1,3)
    # Store binom(s,2)*Q_s to keep every coefficient integral.
    Q = {s:tuple(comb(s,2)*a+C*(b-a) for a,b in zip(P,p))
         for s,p in g.items()}
    ok, detail = separators(Q)
    grouped_bad = []
    if not ok:
        for l in range(2,n):
            # Fix one longest line. The remaining pairs have total mass C-bin(l,2).
            V = {s:tuple(comb(s,2)*a+(C-comb(l,2))*(b-c)
                         for a,b,c in zip(g[l],g[s],P))
                 for s in range(2,min(l,n-l+1)+1)}
            good, why = separators(V)
            if not good:
                grouped_bad.append((l,why))
    print("n", n, "raw", "PASS" if ok else detail,
          "fixed-longest failures", grouped_bad[:3], "count",len(grouped_bad),flush=True)
    if n == 8:
        print("n=8 scaled Q by size:",Q,flush=True)
```
