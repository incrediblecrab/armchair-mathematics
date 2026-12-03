```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm, prod
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Construct J2's degree-100 action from its point stabilizer U3(3).
def add(a,b):
    return (a%3+b%3)%3 + 3*((a//3+b//3)%3)
def neg(a):
    return (-a)%3 + 3*((-(a//3))%3)
def mul(a,b):
    x,y,z,w = a%3,a//3,b%3,b//3
    return (x*z-y*w)%3 + 3*((x*w+y*z)%3)
def bar(a):
    return a%3+3*((-(a//3))%3)
def norm(v):
    a = next(i for i in v if i)
    b = next(i for i in range(1,9) if mul(a,i)==1)
    return tuple(mul(b,i) for i in v)
def tr(a,b):
    return lambda x,y,z:(add(add(x,neg(mul(bar(a),y))),mul(b,z)),add(y,mul(a,z)),z)

pts = sorted({norm((x,y,z)) for x,y,z in product(range(9),repeat=3)
              if add(add(mul(bar(x),z),mul(bar(y),y)),mul(bar(z),x))})
assert len(pts)==63
ug = [bytes(pts.index(norm(f(*v))) for v in pts) for f in
      [tr(1,1),tr(3,1),tr(0,3),lambda x,y,z:(z,neg(y),x)]]
def closure(gens, cap):
    I = bytes(range(len(gens[0])))
    maps = [bytes.maketrans(I,g) for g in gens]
    els, seen = [I], {I}
    for a in els:
        for t in maps:
            b = a.translate(t)
            if b not in seen:
                seen.add(b)
                els.append(b)
                if len(els)>cap:
                    return None
    return els
def cycles(p):
    seen, ans = set(), []
    for i in range(len(p)):
        if i not in seen:
            s = []
            while i not in seen:
                seen.add(i)
                s.append(i)
                i = int(p[i])
            ans.append(s)
    return ans
def order(p):
    return lcm(*map(len,cycles(p)))
U = closure(ug,6048)
assert U and len(U)==6048
UI = bytes(range(63))
ords = [order(u) for u in U]
a = U[ords.index(2)]
for b,d in zip(U,ords):
    if d==3 and order(a.translate(bytes.maketrans(UI,b)))==7:
        L = closure([a,b],168)
        if L and len(L)==168:
            break
else:
    raise AssertionError("no PSL2(7) found")
owner, rr = {}, []
for u in U:
    if u not in owner:
        table = bytes.maketrans(UI,u)
        owner.update((v.translate(table),len(rr)) for v in L)
        rr.append(u)
assert len(rr)==36 and len(owner)==6048
ug100 = []
for g in ug:
    table = bytes.maketrans(UI,g)
    ug100.append([0]+[1+owner[v.translate(table)] for v in rr]+[37+i for i in g])

# Enumerate U3(3)-invariant rank-three graph candidates, rather than
# guessing the adjacency between the two nontrivial suborbits.
def edge_orbits(X,Y):
    pool = {tuple(sorted((x,y))) for x in X for y in Y if x!=y}
    mats = []
    while pool:
        e = min(pool)
        queue = [e]
        pool.remove(e)
        for x,y in queue:
            for g in ug100:
                f = tuple(sorted((g[x],g[y])))
                if f in pool:
                    pool.remove(f)
                    queue.append(f)
        A = np.zeros((100,100),np.uint8)
        x,y = np.array(queue).T
        A[x,y] = A[y,x] = 1
        mats.append(A)
    return mats
def choices(mats,vertex,degree):
    weights = [int(A[vertex].sum()) for A in mats]
    ans = []
    for k in range(1,len(mats)+1):
        for js in combinations(range(len(mats)),k):
            if sum(weights[j] for j in js)==degree:
                ans.append(sum(mats[j] for j in js))
    return ans
X,Y = range(1,37),range(37,100)
root = np.zeros((100,100),np.uint8)
root[0,X] = root[X,0] = 1
opts = [choices(edge_orbits(X,X),1,14),choices(edge_orbits(X,Y),1,21),
        choices(edge_orbits(Y,Y),37,24)]
graphs = []
for B,C,D in product(*opts):
    A = root+B+C+D
    if np.all(A.sum(axis=1)==36) and np.array_equal(A@A,24*np.eye(100)+2*A+12):
        graphs.append(A)
print("Strongly regular (100,36,14,12) candidates:",len(graphs),flush=True)
assert graphs

def transporter(A):
    def rec(c,d):
        while True:
            k = int(max(c.max(),d.max()))+1
            L = np.column_stack([c]+[A[:,c==j].sum(axis=1) for j in range(k)])
            R = np.column_stack([d]+[A[:,d==j].sum(axis=1) for j in range(k)])
            _, v = np.unique(np.vstack((L,R)),axis=0,return_inverse=True)
            c,d = v.ravel()[:100],v.ravel()[100:]
            sc,sd = np.bincount(c,minlength=v.max()+1),np.bincount(d,minlength=v.max()+1)
            if not np.array_equal(sc,sd):
                return None
            if len(sc)==k:
                break
        if k==100:
            p = np.argsort(d)[c]
            assert np.array_equal(A,A[np.ix_(p,p)])
            return p
        j = min((int(s),j) for j,s in enumerate(sc) if s>1)[1]
        a = np.flatnonzero(c==j)[0]
        u = c.copy()
        u[a] = k
        for b in np.flatnonzero(d==j):
            w = d.copy()
            w[b] = k
            p = rec(u,w)
            if p is not None:
                return p
        return None
    c = np.zeros(100,int)
    d = c.copy()
    c[0],d[1] = 1,1
    return rec(c,d)

N = 604800
for A in graphs:
    t = transporter(A)
    if t is None:
        continue
    ti = np.argsort(t)
    gs = ug100+[t[np.asarray(g)[ti]].tolist() for g in ug100]
    J = PermutationGroup([Permutation(g) for g in gs])
    if J.order()==N and J.is_transitive():
        break
else:
    raise AssertionError("J2 not recovered")
print("J2 order",J.order(),"point stabilizer order",N//100,flush=True)

def elements(G):
    bs,sg = G.schreier_sims_incremental()
    ss = [np.array(s.array_form,np.uint8) for s in sg]
    I = np.arange(100,dtype=np.uint8)
    P = I.reshape(1,100)
    for b in bs:
        ts,seen = [I],{b}
        for u in ts:
            for s in ss:
                a = int(s[u[b]])
                if a not in seen:
                    seen.add(a)
                    ts.append(s[u])
        P = P[:,np.stack(ts)].reshape(-1,100)
        ss = [s for s in ss if s[b]==b]
    assert len(P)==G.order()
    return bs,P
bs,P = elements(J)
rng = np.random.default_rng(224)
for _ in range(1000):
    a,b = P[rng.integers(N,size=2)]
    if order(a)>6 or order(b)>8:
        continue
    if PermutationGroup([Permutation(a.tolist()),Permutation(b.tolist())]).order()==N:
        print("Rebuild J2: two zero-based generators in disjoint cycle notation:",
              [[s for s in cycles(g) if len(s)>1] for g in (a,b)],flush=True)
        break

assert 100**len(bs)<2**63
f = 100**np.arange(len(bs),dtype=np.int64)
img = P[:,bs]
key = img@f
orderkey = np.argsort(key)
sk = key[orderkey]
assert np.all(sk[1:]>sk[:-1])
def lookup(v):
    k = v@f
    j = np.searchsorted(sk,k)
    assert np.array_equal(sk[j],k)
    return orderkey[j]
Pinv = np.empty_like(P)
for b in range(0,N,8192):
    Pinv[b:b+8192] = np.argsort(P[b:b+8192],axis=1)
ar = np.arange(N)[:,None]
def conj(g):
    return lookup(Pinv[ar,g[img]])

lab = np.full(N,-1,np.int16)
I = np.arange(100,dtype=np.uint8)
cols,normrows = [],[]
while np.any(lab<0):
    a = int(np.flatnonzero(lab<0)[0])
    c,g = len(cols),P[a]
    powers,z = [I],g
    while not np.array_equal(z,I):
        powers.append(z)
        z = g[z]
    d = len(powers)
    generators = lookup(np.stack([v for k,v in enumerate(powers) if gcd(k,d)==1])[:,bs])
    ca = conj(g)
    normset = np.flatnonzero(np.isin(ca,generators))
    normal = len(normset)
    assert normal%d==0 and N%normal==0
    diag = normal//d
    w,rem = divmod(N*len(generators),d*diag)
    assert not rem
    for b in generators:
        if lab[b]!=c:
            orbit = np.unique(ca if b==a else conj(P[b]))
            assert np.all(lab[orbit]==-1)
            lab[orbit] = c
    assert np.count_nonzero(lab==c)==w
    cols.append((a,d,diag,w))
    if d>1:
        normrows.append((f"N(cyclic column {c} of order {d})",normset))
assert sum(t[3] for t in cols)==N
print("J2 columns (order,diagonal mark,mass)",[t[1:] for t in cols],
      "unrestricted mass",sum(t[3] for t in cols),flush=True)

def row(H,indices):
    h = len(indices)
    assert N%h==0 and 0<h<N
    local = np.bincount(lab[indices],minlength=len(cols))
    m = []
    for a,t in zip(local,cols):
        fix,r = divmod((N//h)*int(a),t[3])
        assert not r
        m.append(fix)
    assert sum(a*t[3] for a,t in zip(m,cols))==N
    omitted = tuple((c,d,w) for c,((_,d,_,w),fix) in enumerate(zip(cols,m)) if not fix)
    D = sum(t[-1] for t in omitted)
    return Fraction(D,N),N//h,H,D,omitted

rows = [row("U3(3) point stabilizer",np.flatnonzero(P[:,0]==0))]
rows += [row(H,S) for H,S in normrows]
for delta,index,H,D,omitted in sorted(rows):
    print(H,"index",index,"D",D,"delta",delta,"margin",325*D-89*N)
    if delta<=min(r[0] for r in rows) or 325*D<=89*N:
        print("  omitted (column,order,mass):",omitted)
print("Cyclic-normalizer rows are not assumed to be a complete maximal list.")
```
