```python
from itertools import combinations
from collections import defaultdict, Counter
import numpy as np
import sympy as sp

# Named parent arrays: Brouwer-Cohen-Neumaier, Distance-Regular Graphs;
# the first three are also catalogued under their names at DistanceRegular.org.
parents = [
    ("Biggs-Smith", (3,2,2,2,1,1,1), (1,1,1,1,1,1,3)),
    ("Foster", (3,2,2,2,2,1,1,1), (1,1,1,1,2,2,2,3)),
    ("Ivanov-Ivanov-Faradjev", (7,6,4,4,4,1,1,1), (1,1,1,2,4,4,6,7)),
    ("Dodecahedron", (3,2,1,1,1), (1,1,1,2,3)),
    ("Tutte 12-cage", (3,2,2,2,2,2), (1,1,1,1,1,3)),
    ("Line graph of Tutte 12-cage", (4,2,2,2,2,2), (1,1,1,1,1,2)),
    ("Binary Golay order-23 parity double (research log)",
     (23,22,21,20,3,2,1), (1,2,3,20,21,22,23)),
]
# Actual additional parents: canonical bipartite doubles of named
# triangle-free SRGs. Their five layers about (x,0) are N(x)_1,
# nonneighbors_0, nonneighbors_1, N(x)_0, {x_1}, excluding x itself
# from "nonneighbors". This gives the arrays directly from k and mu.
for name,k,mu in [
    ("Petersen",3,1), ("Clebsch",5,2), ("Hoffman-Singleton",7,1),
    ("Gewirtz",10,2), ("M22",16,4), ("Higman-Sims",22,6)
]:
    parents.append((name+" bipartite double",
                    (k,k-1,k-mu,mu,1), (1,mu,k-mu,k-1,k)))

def relation_matrices(bb,cc):
    b, c = bb+(0,), (0,)+cc
    n, k = len(b), b[0]
    a = [k-b[h]-c[h] for h in range(n)]
    T = np.zeros((n,n),dtype=object)
    for h in range(n):
        T[h,h] = a[h]
        if h: T[h,h-1] = c[h]
        if h+1<n: T[h,h+1] = b[h]
    M = [np.eye(n,dtype=object), T]
    for s in range(1,n-1):
        H = T@M[s] - a[s]*M[s] - b[s-1]*M[s-1]
        assert np.all(H%c[s+1] == 0)
        M.append(H//c[s+1])
    assert np.all(T@M[-1] == a[-1]*M[-1]+b[-2]*M[-2])
    assert all(np.all(H>=0) and np.all(H.sum(axis=1)==H[0].sum()) for H in M)
    A = sum(M)
    assert np.all(A == A[0,:])
    return M

def fused(B):
    n = len(B)
    layers, seen = [[0]], {0}
    while True:
        counts = B[:,layers[-1]].sum(axis=1)
        L = [h for h in range(n) if h not in seen and counts[h]]
        if not L: break
        layers.append(L)
        seen.update(L)
    if len(seen)!=n: return "disconnected",None
    if len(layers)<6: return "diameter<5",None
    cols = np.stack([B[:,L].sum(axis=1) for L in layers],axis=1)
    Q = []
    for t,L in enumerate(layers):
        if not np.all(cols[L,:]==cols[L[0],:]): return "unequal counts",None
        row = cols[L[0],:]
        assert all(not z or abs(j-t)<=1 for j,z in enumerate(row))
        Q.append(row)
    d = len(layers)-1
    return "DR",(tuple(int(Q[j][j+1]) for j in range(d)),
                 tuple(int(Q[j][j-1]) for j in range(1,d+1)))

survivors = defaultdict(list)
total = Counter()
for name,bb,cc in parents:
    M = relation_matrices(bb,cc)
    d = len(bb)
    tally = Counter()
    for r in range(1,(d if d<=12 else 2)+1):
        for S in combinations(range(1,d+1),r):
            status,ia = fused(sum(M[s] for s in S))
            tally[status] += 1
            if S==(1,): assert ia==(bb,cc),name
            if ia: survivors[ia].append((name,S))
    total.update(tally)
    print("PARENT",name,"v=",sum(sum(H[0]) for H in M),dict(tally))
print("TOTAL",dict(total),"distinct surviving arrays",len(survivors))

x = sp.Symbol("x")
def P(f): return sp.Poly(f,x,domain=sp.QQ)
X,one = P(x),P(1)
def enclosure(f,I):
    lo = hi = 0
    l,r = I
    for z in f.all_coeffs():
        terms = (lo*l,lo*r,hi*l,hi*r)
        lo,hi = min(terms)+z,max(terms)+z
    return lo,hi

def compare_array(bb,cc):
    b,c = bb+(0,),(0,)+cc
    d,k = len(bb),bb[0]
    a = [k-b[t]-c[t] for t in range(d+1)]
    prev,cur = one,X-a[0]
    for j in range(1,d+1):
        prev,cur = cur,(X-a[j])*cur-b[j-1]*c[j]*prev
    roots = []
    for f,m in cur.factor_list()[1]:
        assert m==1
        for I,e in f.intervals(eps=sp.Rational(1,10**35)):
            assert e==1
            roots.append((I,f))
    roots.sort(key=lambda t:t[0])
    assert len(roots)==d+1 and all(roots[i][0][1]<roots[i+1][0][0] for i in range(d))
    assert roots[-1][0]==(k,k)
    I,f = roots[-2]
    u = [one,X.mul_ground(sp.Rational(1,k)).rem(f)]
    for j in range(1,d):
        u.append(((X-a[j])*u[j]-c[j]*u[j-1]).mul_ground(sp.Rational(1,b[j])).rem(f))
    assert ((X-a[d])*u[d]-c[d]*u[d-1]).rem(f).is_zero
    def D(i,j): return (i*i*(one-u[j])-j*j*(one-u[i])).rem(f)
    def sign(g):
        if g.is_zero: return 0
        lo,hi = enclosure(g,I)
        assert lo>0 or hi<0,(g,I)
        return 1 if lo>0 else -1
    if I[0]==I[1]:
        shortI=I
    else:
        shortI=(sp.floor(1000*I[0])/1000,sp.ceiling(1000*I[1])/1000)
        assert cur.count_roots(*shortI)==1
    records=[]
    for i in range(d//2+1,d-1):
        g,h = D(i,d-1),D(i,d)
        margin = g if sign(g-h)<=0 else h
        records.append((i,g,h,sign(g),sign(h),margin,enclosure(margin,I)))
    return f,shortI,records,sign(D(d-1,d))

ranking=[]
hits=[]
for ia,origins in survivors.items():
    f,I,records,endpoint = compare_array(*ia)
    sig = [(i,sg,sh) for i,g,h,sg,sh,m,interval in records]
    print("ARRAY",ia,"origins",origins,"theta1",f.as_expr(),I,
          "D signs (i,d-1 comparison,d comparison)",sig,
          "sign D(d-1,d)",endpoint)
    for i,g,h,sg,sh,m,interval in records:
        row=(interval,origins[0],i,f.as_expr(),I,g.as_expr(),h.as_expr(),ia)
        ranking.append(row)
        if sg>0 and sh>0: hits.append(row)
print("HITS",hits)
# Closest = largest min(D(i,d-1),D(i,d)) over all tested arrays and i.
# Use rational enclosures for ordering; print all unresolved ties, if any.
best_lower=max(t[0][0] for t in ranking)
for interval,origin,i,f,I,g,h,ia in ranking:
    if interval[1]>=best_lower:
        print("CLOSEST",origin,"i",i,"array",ia,"theta1 root",f,I,
              "D(i,d-1) =",g,"D(i,d) =",h)
        print("certified bounds on min(D,D), units 1/1000000:",
              sp.floor(10**6*interval[0]),sp.ceiling(10**6*interval[1]))
```
