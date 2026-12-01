```python
from math import comb, factorial
from time import monotonic

# De Casteljau subdivision on 0<u<1, with z=-u/(1-u).
# The signs of the Bernstein coefficients give the Descartes bound.
# One variation certifies one simple interior root; zero certifies none.
def negative_isolation(g):
    m = len(g)-1
    a = [(-1)**i * c * factorial(i) * factorial(m-i) for i,c in enumerate(g)]
    stack = [(a,0)]
    isolated = midpoint = maxdepth = 0
    while stack:
        b,depth = stack.pop()
        maxdepth = max(maxdepth, depth)
        signs = [v > 0 for v in b if v]
        changes = sum(s != t for s,t in zip(signs,signs[1:]))
        if changes <= 1:
            isolated += changes
            continue
        if depth >= 160:
            return None, midpoint, maxdepth
        left, right = [], []
        for k in range(m,-1,-1):
            left.append(b[0] << k)
            right.append(b[-1] << k)
            if k:
                b = [v+w for v,w in zip(b,b[1:])]
        if not left[-1]:
            midpoint += 1
        stack.append((left,depth+1))
        stack.append((right[::-1],depth+1))
    return isolated+midpoint, midpoint, maxdepth

def scan(q,limit,seconds):
    start = monotonic()
    H, row = [[1]], [1]
    deepest = (0,0)
    for r in range(1,limit+1):
        row = [1]+[row[d-1]+q**d*row[d] for d in range(1,r)]+[1]
        # Theorem 4.1 grouped by last jump d, |mu_d|=q^binom(d,2).
        # Add each polynomial times x+...+x^(d-1) by endpoint differences.
        c0 = q**comb(r,2)
        diff = [0]*(r+1)
        for d in range(2,r+1):
            w = row[d]*q**comb(d,2)
            for i,c in enumerate(H[r-d]):
                v = w*c
                diff[i+1] += v
                diff[i+d] -= v
        h, running = [], 0
        for i in range(r):
            running += diff[i]
            h.append(running + (c0 if i == 0 else 0))
        assert h[0] == c0 and h == h[::-1]
        H.append(h)
        n = r-1
        g = []
        for j in range(n//2+1):
            g.append(h[j]-sum(g[i]*comb(n-2*i,j-i) for i in range(j)))
        assert all(v > 0 for v in g)
        if (q,r) == (2,7):
            assert g == [2097152,16694272,20788128,2329560]
        count, mid, depth = negative_isolation(g)
        if depth > deepest[0]:
            deepest = (depth,r)
        if count != len(g)-1:
            print("RECHECK PG(r-1,q):",r,q,"degree",len(g)-1,
                  "distinct negative count",count,"midpoint hits",mid,"depth",depth,flush=True)
            import sympy as sp
            z = sp.Symbol("z")
            p = sp.Poly.from_list(g[::-1],z)
            cert = [(f.degree(),e,int(f.count_roots(-sp.oo,0))) for f,e in p.sqf_list()[1]]
            print("exact (degree,multiplicity,negative Sturm count):",cert,flush=True)
            if sum(e*k for _,e,k in cert) != p.degree():
                print("COUNTEREXAMPLE PG",r-1,q,"Gamma ascending",g,flush=True)
                return False
        if r % 32 == 0 or r == limit or monotonic()-start >= seconds:
            print("q",q,"all ranks 1..",r,"passed; endpoint degree and distinct negative count",
                  len(g)-1,count,"max subdivision depth and first rank attaining it",deepest,
                  "seconds",round(monotonic()-start,1),flush=True)
        if monotonic()-start >= seconds:
            break
    return True

for q,limit,seconds in [(2,200,125),(3,120,45),(4,96,30),(5,88,25),(8,64,15),(9,64,15)]:
    if not scan(q,limit,seconds):
        break
```
