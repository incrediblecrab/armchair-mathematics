```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial
from time import monotonic

# Same graph construction, now allowing any number of distinct leg sizes
# and every feasible k >= 4, still with total size <= 60.
N, B = 60, 512
X = 1 << B
F = [factorial(i) for i in range(N+1)]
C = [[comb(i,j) for j in range(i+1)] for i in range(N+1)]
start = monotonic()

@cache
def word(n, zeros):
    if not n:
        return 1
    r = n - zeros.bit_count()
    acc = rank = 0
    z = zeros
    for i in range(1,n+1):
        rank += 1 - (z & 1)
        z >>= 1
        v = C[n][i]*word(n-i,z)
        term = (v << (B*(rank+1))) - v
        acc += -term if rank & 1 else term
    q, rem = divmod(acc,X-1)
    assert rem == 0
    return ((-1 if r & 1 else 1) << (B*r)) - q

def gamma(raw,n):
    h,rem = divmod(raw,F[n])
    assert rem == 0
    L = n-5
    coeff = []
    for j in range(L+1):
        v = (h + X//2) % X - X//2
        coeff.append(v)
        h = (h-v) >> B
    assert h == 0 and coeff == coeff[::-1]
    g = []
    for j in range(L//2+1):
        g.append(coeff[j]-sum(a*C[L-2*i][j-i] for i,a in enumerate(g)))
    return tuple(g)

def model(n):
    @cache
    def inner(u,p):
        mask = (3 << (n-2)) | (1 << (n-u))
        return sum(F[p-u]//F[p+1-v]*F[n-v]*word(n,mask | (1 << (n-v)))
                   for v in range(u+1,p+2))
    @cache
    def W(l,p):
        return ((l-1)*(p-l)*(n-p) *
                sum(F[l-2]//F[l+1-u]*inner(u,p) for u in range(3,l+2)))
    sizes = range(3,n-8)
    pairs = [(s,t) for s in sizes for t in range(s,n-5-s)]
    w = W(2,3)
    bundle = {s:W(s,s+1)+2*W(2,s+1) for s in sizes}
    U = gamma(6*comb(n,3)*w,n)
    ls = {s:gamma(s*(n-s)*bundle[s]
                  -6*(comb(s,2)*(n-s)+comb(s,3))*w,n) for s in sizes}
    es = {(s,t):gamma(s*W(s,s+t)+t*W(t,s+t)+2*s*t*W(2,s+t)
                      -s*t*(bundle[s]+bundle[t]),n) for s,t in pairs}
    inner.cache_clear()
    W.cache_clear()
    return U,ls,es

def partitions(left,lo,prefix=()):
    if len(prefix)>=3 and left>=lo:
        yield prefix+(left,)
    for s in range(lo,left//2+1):
        yield from partitions(left-s,s,prefix+(s,))

def value(g,t):
    d = len(g)-1
    if t is None:
        return (-1)**d*g[-1]
    a,h = t
    v = g[-1]
    for j,c in enumerate(reversed(g[:-1]),1):
        v = -a*v + (c << (h*j))
    return v

def mids(g):
    d = len(g)-1
    for bits in (3,5,7):
        runs = []
        last = 1
        for e in range(-72,15):
            for m in range(1<<bits,2<<bits):
                a,h = m << max(0,e-bits),max(0,bits-e)
                while h and not a&1:
                    a >>= 1
                    h -= 1
                t = a,h
                v = value(g,t)
                if v:
                    sign = 1 if v>0 else -1
                    if sign!=last:
                        runs.append([])
                        last = sign
                    if runs:
                        runs[-1].append(t)
        if len(runs)==d:
            return [(0,0)] + [R[len(R)//2] for R in runs[:-1]] + [None],bits
    raise ArithmeticError(d)

total = old = graphs = checks = 0
misses = []
neg_edges = zero_edges = pos_edges = mixed_probes = 0
edge_coeff_signs = Counter()
max_profile_types = 0
worst_ratio = Fraction(2)
worst_record = None
widest_grid = 0

for n in range(12,N+1):
    U,ls,es = model(n)
    pairs = list(es)
    ix = {p:n+i for i,p in enumerate(pairs)}
    rows = []
    for parts in partitions(n,3):
        P = tuple(Counter(parts).items())
        k = len(parts)
        max_profile_types = max(max_profile_types,len(P))
        old += int(k<=12 and 2<=len(P)<=3)
        graphs += 1 << comb(k,2)
        terms = [(s,a) for s,a in P]
        for i,(s,a) in enumerate(P):
            if a>=2:
                terms.append((ix[s,s],comb(a,2)))
            for t,b in P[i+1:]:
                terms.append((ix[s,t],a*b))
        rows.append((parts,terms))
    total += len(rows)
    ts,bits = mids(U)
    widest_grid = max(widest_grid,bits)
    checks += len(rows)*len(ts)
    for p,g in es.items():
        edge_coeff_signs[tuple(sorted(set((v>0)-(v<0) for v in g)))] += 1
    for j,t in enumerate(ts):
        sign = (-1)**j
        u = sign*value(U,t)
        assert u>0
        weights = [0]*n
        for s,g in ls.items():
            weights[s] = sign*value(g,t)
        e = [sign*value(es[p],t) for p in pairs]
        neg_edges += sum(v<0 for v in e)
        pos_edges += sum(v>0 for v in e)
        zero_edges += e.count(0)
        mixed_probes += int(min(e)<0<max(e))
        weights.extend(min(0,v) for v in e)
        vmin,idx = min((u+sum(a*weights[i] for i,a in terms),idx)
                       for idx,(_,terms) in enumerate(rows))
        if vmin<=0:
            misses.append((n,j,t,rows[idx][0],vmin))
        if vmin*worst_ratio.denominator < u*worst_ratio.numerator:
            worst_ratio = Fraction(vmin,u)
            parts = rows[idx][0]
            included = [(s,t0) for (s,t0),v in zip(pairs,e) if v<0
                        and s in parts and t0 in parts and (s!=t0 or parts.count(s)>=2)]
            worst_record = n,j,t,parts,included
    if n==15:
        print("n=15 single-edge increments, representative types:",
              {p:es[p] for p in [(3,3),(3,4),(3,5),(4,5)]},flush=True)
    if n in (12,20,30,40,50,60):
        print("n, profiles at n, cumulative failed probes, seconds:",
              n,len(rows),len(misses),round(monotonic()-start,1),flush=True)

assert old == 28625
print("all profiles, profile/labeled-graph pairs, exact profile signs:",
      total,graphs,checks)
print("max distinct sizes, max grid bits, unresolved:",max_profile_types,widest_grid,len(misses))
print("first misses:",misses[:4])
print("edge-type/probe signed increments negative, zero, positive; mixed probes:",
      neg_edges,zero_edges,pos_edges,mixed_probes)
print("edge increment coefficient sign sets:",dict(edge_coeff_signs))
print("smallest signed graph minimum / signed uniform value:",worst_ratio)
print("attained at (n,sign index,dyadic probe,leg sizes,included edge types):",worst_record)
```
