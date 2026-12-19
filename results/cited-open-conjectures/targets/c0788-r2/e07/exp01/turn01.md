```python
from math import comb, prod
from itertools import permutations, product, combinations
from collections import Counter
from bisect import bisect_left
from functools import lru_cache

T = comb(29, 14)
def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

P2 = [sum(C(o, j)*C(29-o, 14-j) for j in range(0, 15, 2)) for o in range(30)]
B = [sum(C(m, j)*C(29-2*m, 14-2*j) for j in range(8)) for m in range(15)]
K = {(c,o): tuple(sum((-1)**j*C(o,j)*C(c-o,k-j) for j in range(k+1))
                   for k in range(min(c,14)+1))
     for c in range(29) for o in range(max(0,c-14), min(c,14)+1)}

# Pack z-degree k and residue r at bit 27*(k+30*r).
# No carry: every coefficient is <= T < 2**27, and total degree is 29.
M = (1 << (27*30*7))-1
F = [[pow(1+(1 << (27*(1+30*r))), c, M) for c in range(29)] for r in range(7)]
def p7(h):
    x = 1
    for r,c in enumerate(h):
        if c:
            x = x*F[r][c] % M
    return (x >> (27*14)) & ((1 << 27)-1)

def shapes(s, slots, cap):
    if slots == 0:
        if s == 0:
            yield ()
        return
    for a in range(min(s,cap), (s+slots-1)//slots-1, -1):
        for tail in shapes(s-a, slots-1, a):
            yield (a,)+tail

aff = [tuple((a+d*i)%7 for i in range(7)) for a in range(7) for d in range(1,7)]
def representatives(shape):
    # The largest and second-largest bins can be placed at 0 and 1.
    for tail in sorted(set(permutations(shape[2:]))):
        h = shape[:2]+tail
        tied = [tuple(h[i] for i in p) for p in aff if h[p[0]]==h[0] and h[p[1]]==h[1]]
        if max(tied)==h:
            yield h, 42//tied.count(h)

def bound_distribution(shape):
    # Count leaves by total odd population and final disjoint-pair count.
    # Odd population <=14 selects exactly one of each global parity flip.
    d = {(0,0):1}
    for c in filter(None,shape):
        e = Counter()
        for (o,m),w in d.items():
            for j in range(max(0,c-14), min(c,14,14-o)+1):
                e[o+j,m+min(j,c-j)] += w
        d = e
    cuts = Counter()
    for (o,m),w in d.items():
        cuts[3*P2[o]+12*B[m]-T] += w
    xs = sorted(cuts)
    suffix = [0]*(len(xs)+1)
    for i in reversed(range(len(xs))):
        suffix[i] = suffix[i+1]+cuts[xs[i]]
    return xs,suffix

def small_sieve(h, P, expected):
    bins = [(r,c) for r,c in enumerate(h) if c]
    terms = [ks for ks in product(*(range(min(c,14)+1) for _,c in bins))
             if sum(ks)==14 and sum(k*r for k,(r,c) in zip(ks,bins))%7==0]
    assert sum(prod(C(c,k) for k,(_,c) in zip(ks,bins)) for ks in terms)==P
    L = len(bins)
    los = [max(0,c-14) for _,c in bins]
    his = [min(c,14) for _,c in bins]
    totals = Counter()
    best = None
    def visit(i,o,m,odds):
        nonlocal best
        lo,hi = o+sum(los[i:]), min(14,o+sum(his[i:]))
        if lo>hi or T+4*P-3*max(P2[lo:hi+1])-12*B[m+sum(los[i:])]>0:
            return
        if i<L:
            c = bins[i][1]
            for j in range(los[i],min(his[i],14-o)+1):
                visit(i+1,o+j,m+min(j,c-j),odds+(j,))
            return
        totals["bound leaves"] += 1
        tables = [K[c,j] for (_,c),j in zip(bins,odds)]
        Q = sum(prod(t[k] for t,k in zip(tables,ks)) for ks in terms)
        assert abs(Q)<=B[m] and (P+Q)%2==0
        S = T+4*P-3*P2[o]+12*Q
        if S<=0:
            totals["negative" if S<0 else "zero"] += 1
            item = (S,h,odds,P,P2[o],Q)
            if best is None or item<best:
                best = item
    visit(0,0,0,())
    assert totals["bound leaves"]==expected
    return totals,best

stats = {}
small = Counter()
best = None
labeled7 = labeled14 = 0
for shape in shapes(29,7,28):
    xs,suffix = bound_distribution(shape)
    support = sum(c>0 for c in shape)
    row = stats.setdefault(support, [0,0,0,0])
    for h,orbit in representatives(shape):
        P = p7(h)
        passing = suffix[bisect_left(xs,4*P)]
        row[0] += 1
        row[1] += suffix[0]
        row[2] += passing
        row[3] += bool(passing)
        labeled7 += orbit
        labeled14 += 2*orbit*suffix[0]
        if support<=3:
            t,b = small_sieve(h,P,passing)
            small.update(t)
            if b is not None and (best is None or b<best):
                best = b

assert labeled7 == comb(35,6)-7
assert labeled14 == comb(42,13)-14*comb(27,13)
print("T =",T,"B_m =",B)
print("support: [affine mod-7 profiles, parity splits, leaves passing bound, profiles with passing leaves]")
for i in sorted(stats):
    print(i,stats[i])
print("labeled profile checks (mod 7, mod 14):",labeled7,labeled14)
print("exact scores, support <=3 (residual stabilizers not quotiented):",dict(small))
print("minimum (S, mod-7 bins, odd counts in occupied bins, P7, P2, Q):",best)

# End-to-end check on one profile: two full rows and one singleton.
# Its horizontal mod-7 refinement is unique up to translation.
A = [(x,y) for y in (0,1) for x in range(14)]+[(0,2)]
D = [Counter() for _ in range(15)]
D[0][0,0] = 1
for i,(x,y) in enumerate(A):
    for k in range(min(14,i+1),0,-1):
        for (u,v),w in D[k-1].items():
            D[k][(u+x)%14,(v+y)%14] += w
Ps = {d:sum(w for (u,v),w in D[14].items() if v%d==0) for d in (2,7,14)}
S = T+24*Ps[14]-8*Ps[7]-3*Ps[2]
assert sum(D[14].values())==T and D[14][0,0]==91
# Two projected-zero subset equations differ by a doubled fibre.
common = [i for i,(x,y) in enumerate(A) if y==2 or (y==1 and x%7!=0)]
U,V = common+[0],common+[7]
for J in (U,V):
    assert len(set(J))==14 and sum(A[i][1] for i in J)%14==sum(A[i][0] for i in J)%7==0
assert set(U)^set(V)=={0,7}
print("full rows 0,1 + (0,2):",Ps,"S =",S,"N =",D[14][0,0],
      "GF(2) contradiction: subset equations force b[0]=b[7], double requires opposite bits")
```
