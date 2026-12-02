```python
from math import comb
from collections import Counter

R = 72
Q = (2, 3, 5, 7, 11, 17, 31, 101, 1009, 65537)
K = 46
D = 1 << K
B = [[(-1)**i * comb(j-i, i) for i in range(j//2+1)] for j in range(R+1)]

def endpoint_rows(q):
    G = [[int(j == 0) for j in range(R+1)] for _ in range(R+1)]
    powers = [q**j for j in range(R+1)]
    for n in range(1, R+1):
        for j in range(1, n+1):
            G[n][j] = G[n-1][j-1] + powers[j]*G[n-1][j]
    full = [[1]]
    for r in range(1, R+1):
        d = (r-1)//2
        ps = [[(-1)**(r+1)*x for x in B[r-1]] for _ in range(3)]
        for j in range(1, r):
            v = [0]*(d+1)
            for i, a in enumerate(full[r-j]):
                for k, b in enumerate(B[j]):
                    v[i+k] += a*b
            n,e,f = G[r][j],G[r-1][j],G[r-2][j]
            for p,c in zip(ps,(n,n-e,n-e-(q-2)*(e-f))):
                c *= (-1)**(j+1)
                for k,z in enumerate(v):
                    p[k] += c*z
        full.append(ps[0])
        if r >= 3:
            yield r, [[c*powers[i] for i,c in enumerate(p)] for p in ps]

# Evaluate D^d sum_i p_i (-t/D)^i by integer Horner.
def evaluator(p):
    d = len(p)-1
    lead = p[-1]
    tail = [p[d-j] << (K*j) for j in range(1,d+1)]
    def val(t):
        h = lead
        for c in tail:
            h = c-t*h
        return h
    return val

# Root locations of a small integer approximation only propose separators.
# Try the preceding rank's roots, then the current polynomial's critical points.
def centers(p, old=None):
    if min(p) <= 0:
        return None
    d = len(p)-1
    if not d:
        return []
    val = evaluator(p)
    hi = D*(2+p[-2]//p[-1])
    def brackets(ns):
        if ns is None or len(ns)<d-1:
            return None
        a = [0] + ns[:d-1] + [hi]
        if all(x<y for x,y in zip(a,a[1:])) and all(
                (-1)**k*val(t)>0 for k,t in enumerate(a)):
            return a
    a = brackets(old)
    if a is None:
        a = brackets(centers([i*p[i] for i in range(1,d+1)]))
    if a is None:
        return None
    out = []
    for k,(lo,up) in enumerate(zip(a,a[1:])):
        while up-lo>1:
            m = (lo+up)//2
            y = val(m)
            if not y:
                lo = up = m
            elif (y>0) == (k%2==0):
                lo = m
            else:
                up = m
        out.append((lo+up)//2)
    return out

def common(ps,rs):
    if any(v is None for v in rs):
        return False
    d = len(ps[0])-1
    ns = [(max(v[i] for v in rs)+min(v[i+1] for v in rs))//2 for i in range(d-1)]
    if not all(0<a<b for a,b in zip(ns,ns[1:])) or (ns and ns[0]<=0):
        return False
    for p in ps:
        val = evaluator(p)
        if p[0]<=0 or p[-1]<=0 or any((-1)**k*val(t)<=0 for k,t in enumerate(ns,1)):
            return False
    return True

counts, misses = Counter(), []
for q in Q:
    old = [[],[],[]]
    for r,ps in endpoint_rows(q):
        rs = []
        for p,prev in zip(ps,old):
            shift = max(0,max(p).bit_length()-320)
            rs.append(centers([c>>shift for c in p],prev))
        old = rs
        if r<=22:
            continue
        if common(ps,rs):
            counts["all three endpoints"] += 1
        elif common(ps[:1],rs[:1]) and common(ps[1:],rs[1:]):
            counts["undeleted separately"] += 1
        else:
            misses.append((q,r))
            # Lack of common separators alone is not a counterexample.
            import sympy as sp
            z = sp.Symbol("z")
            ms = range(q) if q<=101 else sorted({0,1,2,q//4,q//2,3*q//4,q-2,q-1})
            for m in ms:
                p = (ps[0] if not m else ps[1] if q==2 else
                     [(a*(q-1-m)+b*(m-1))//(q-2) for a,b in zip(ps[1],ps[2])])
                f = sp.Poly.from_list(p[::-1],z).sqf_part()
                n = f.count_roots(-sp.oo,0)
                if n != f.degree():
                    print("COUNTEREXAMPLE q,r,m; square-free degree, negative roots:",
                          q,r,m,f.degree(),n,flush=True)
                    raise SystemExit
    print("q",q,"ranks 23..72; cumulative certificates",dict(counts),
          "cumulative misses",len(misses),flush=True)
print("uncertified common-separator pairs:",misses)
```
