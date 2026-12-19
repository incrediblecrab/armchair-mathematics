```python
from collections import Counter
from functools import lru_cache
from itertools import permutations
import numpy as np
import sympy as sp

x = sp.Symbol("x")
X = sp.Poly(x, x, domain=sp.QQ)
one = X**0

def metric_scheme(b, c):
    b, c = tuple(b)+(0,), (0,)+tuple(c)
    r, k = len(b), b[0]
    a = [k-b[i]-c[i] for i in range(r)]
    L = np.zeros((r,r), dtype=object)
    for i in range(r):
        L[i,i] = a[i]
        if i: L[i,i-1] = c[i]
        if i+1 < r: L[i,i+1] = b[i]
    P = [np.eye(r, dtype=object), L]
    for i in range(1,r-1):
        N = L @ P[i] - a[i]*P[i] - b[i-1]*P[i-1]
        assert np.all(N % c[i+1] == 0)
        P.append(N // c[i+1])
    assert np.all(L @ P[-1] == a[-1]*P[-1] + b[-2]*P[-2])
    return np.array(P, dtype=object)

def conjugacy_scheme(n):
    def typ(p):
        seen, sizes = set(), []
        for i in range(n):
            if i not in seen:
                j, s = i, 0
                while j not in seen:
                    seen.add(j)
                    j, s = p[j], s+1
                sizes.append(s)
        return tuple(sorted(sizes, reverse=True))
    types = {p:typ(p) for p in permutations(range(n))}
    labels = sorted(set(types.values()))
    ix = {p:labels.index(t) for p,t in types.items()}
    rep = {j:p for p,j in ix.items()}
    r = len(labels)
    P = np.zeros((r,r,r), dtype=object)
    for h,y in rep.items():
        inv = tuple(y.index(i) for i in range(n))
        for z,j in ix.items():
            s = ix[tuple(inv[t] for t in z)]
            P[s,h,j] += 1
    return P

@lru_cache(None)
def scores(b0,c0):
    d, k = len(b0), b0[0]
    b, c = b0+(0,), (0,)+c0
    a = tuple(k-B-C for B,C in zip(b,c))
    prev, F = one, X-a[0]
    for j in range(1,d+1):
        prev, F = F, (X-a[j])*F-b[j-1]*c[j]*prev
    G = F.exquo(X-k)
    roots = G.intervals(eps=sp.Rational(1,2**24))
    assert len(roots) == d and all(m == 1 for _,m in roots)
    interval = roots[-1][0]
    assert interval[1] < k
    S = [0*one,one]
    for j in range(1,d):
        delta = k*one + (X-k)*S[j] + c[j]*(S[j]-S[j-1])
        S.append(S[j] + delta.mul_ground(sp.Rational(1,b[j])))
    residual = (X-k)*S[d] + k*one + c[d]*(S[d]-S[d-1])
    # Normalization cancels the trivial root k. The terminal equation
    # consequently has degree d, not d+1.
    assert residual == G.mul_ground(residual.LC())

    def sign(P):
        l,h = interval
        if l == h: return int(sp.sign(P.eval(l)))
        if P.is_zero: return 0
        g = G.gcd(P)
        if g.degree() and g.count_roots(l,h): return 0
        while True:
            lo = hi = 0
            for z in P.all_coeffs():
                v = (lo*l,lo*h,hi*l,hi*h)
                lo,hi = min(v)+z,max(v)+z
            if lo > 0: return 1
            if hi < 0: return -1
            l,h = G.refine_root(l,h,steps=8)

    def test(i,e): return sign(i*i*S[e]-e*e*S[i])
    inner = [(i,test(i,d-1),test(i,d),test(i,i+2))
             for i in range(d//2+1,d-1)]
    return G,interval,S,inner,test(d-1,d)

def bits(z):
    while z:
        a = z & -z
        yield a.bit_length()-1
        z ^= a

totals, groups, examples = Counter(), {}, {}
nearest = {}
def search(group,name,P):
    r = len(P)
    val = P[:,0,:].sum(axis=1)
    assert np.all(P >= 0) and np.array_equal(P[0],np.eye(r,dtype=object)), name
    assert np.all(P.sum(axis=2) == val[:,None]), name
    assert np.all(P.sum(axis=0) == val[None,:]), name
    W = val[None,:,None]*P
    assert np.array_equal(W, W.transpose(0,2,1)), name
    supp = [tuple(sum(1<<j for j in range(r) if row[j]) for row in M) for M in P]
    unions = [(0,)*r]
    C = Counter(schemes=1)
    for m in range(1,1<<(r-1)):
        C["unions"] += 1
        bit = m & -m
        rows = tuple(a|b for a,b in zip(unions[m^bit],supp[bit.bit_length()]))
        unions.append(rows)
        layers, hit, front = [1],1,1
        while front:
            nxt = 0
            for h in bits(front): nxt |= rows[h]
            front = nxt & ~hit
            if front:
                layers.append(front)
                hit |= front
        assert layers[1] == m<<1
        disconnected = hit != (1<<r)-1
        C["disconnected"] += int(disconnected)
        d = len(layers)-1
        if d < 5: continue
        C["D>=5"] += 1
        rel = tuple(j+1 for j in bits(m))
        B = sum(P[j] for j in rel)
        parts = [list(bits(z)) for z in layers]
        counts = np.column_stack([B[:,J].sum(axis=1) for J in parts])
        if any(not np.all(counts[J] == counts[J[0]]) for J in parts): continue
        L = counts[[J[0] for J in parts]]
        b = tuple(int(L[j,j+1]) for j in range(d))
        c = tuple(int(L[j,j-1]) for j in range(1,d+1))
        C["DR"] += 1
        C["DR_disconnected"] += int(disconnected)
        C["DR_multi"] += int(len(rel)>1)
        G,(l,h),S,inner,endcmp = scores(b,c)
        C[("larger_endpoint_D","endpoints_tie","larger_endpoint_D-1")[endcmp+1]] += 1
        if len(rel)>1 and l==h and group not in examples:
            examples[group] = (name,rel,b,c,l,
                tuple(i*i/S[i].eval(l) for i in range(d//2+1,d+1)))
        for i,p,q,step in inner:
            C["interior_tests"] += 1
            C["strict_loss_to_both"] += int(max(p,q)<0)
            C["two_step_drops"] += int(step>0)
            if l==h and len(rel)>1:
                gaps = tuple((i*i*S[e]-e*e*S[i]).eval(l) for e in (d-1,d))
                ratio = min(i*i*S[e].eval(l)/(e*e*S[i].eval(l)) for e in (d-1,d))
                if group not in nearest or ratio > nearest[group][0]:
                    nearest[group] = (ratio,name,rel,b,c,l,i,gaps)
            if min(p,q)>0:
                C["counterexample_indices"] += 1
                print("COUNTEREXAMPLE", name, rel, "array", b,c,
                      "theta = unique root of",G.as_expr(),"in",(l,h),"i",i,
                      "positive gaps",[(i*i*S[e]-e*e*S[i]).as_expr()
                                        for e in (d-1,d)],flush=True)
    totals.update(C)
    groups.setdefault(group,Counter()).update(C)
    if group=="original":
        print(name, "unions, D>=5, DR, DR_multi, DR_disconnected, interior_tests:",
              *(C[s] for s in ("unions","D>=5","DR","DR_multi","DR_disconnected","interior_tests")),
              flush=True)

arrays = [
 ("Foster",(3,2,2,2,2,1,1,1),(1,1,1,1,2,2,2,3)),
 ("Ivanov-Ivanov-Faradzev",(7,6,4,4,4,1,1,1),(1,1,1,2,4,4,6,7)),
 ("Biggs-Smith",(3,2,2,2,1,1,1),(1,1,1,1,1,1,3)),
 ("Desargues",(3,2,2,1,1),(1,1,2,2,3)),
 ("Tutte 12-cage",(3,2,2,2,2,2),(1,1,1,1,1,3)),
 ("dodecahedron",(3,2,1,1,1),(1,1,1,2,3)),
 ("shortened extended ternary Golay",(22,20,18,2,1),(1,2,9,20,22)),
 ("binary parent 23",(23,22,21,20,3,2,1),(1,2,3,20,21,22,23)),
 ("binary parent 22",(22,21,20,3,2,1),(1,2,3,20,21,22))]
for nm,k,mu in [("Hoffman-Singleton",7,1),("Gewirtz",10,2),("M22",16,4),("Higman-Sims",22,6)]:
    arrays.append(("bipartite double "+nm,(k,k-1,k-mu,mu,1),(1,mu,k-mu,k-1,k)))
for name,b,c in arrays: search("original",name,metric_scheme(b,c))
search("exceptional","binary replacement 22",
       metric_scheme((22,21,20,16,6,2,1),(1,2,6,16,20,21,22)))

for d in range(5,12):
    for q in (2,3,4):
        b = tuple((d-i)*(q-1) for i in range(d))
        search("Hamming",f"H({d},{q})",metric_scheme(b,range(1,d+1)))
    for n in (2*d,2*d+1,2*d+3):
        b = tuple((d-i)*(n-d-i) for i in range(d))
        c = tuple(i*i for i in range(1,d+1))
        search("Johnson",f"J({n},{d})",metric_scheme(b,c))
    for n in (2*d,2*d+1):
        search("polygons",f"C{n}",metric_scheme((2,)+(1,)*(d-1),
                                                 (1,)*(d-1)+(2-(n%2),)))
for n in (5,6):
    search("conjugacy",f"S{n} conjugacy classes",conjugacy_scheme(n))
for group,C in groups.items(): print(group, dict(sorted(C.items())))
print("TOTAL",dict(sorted(totals.items())))
print("Distinct eligible intersection arrays:", scores.cache_info().currsize)
for rec in examples.values(): print("Multi-relation example (scheme, union, b, c, theta1, eligible T):",rec)
for rec in nearest.values(): print("Closest rational-theta multi-relation case by endpoint ratio (ratio, scheme, union, b,c,theta1,i,gaps):",rec)
```
