```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from math import factorial, prod, lcm
from hashlib import sha256
import random
import numpy as np
import sympy as sp
import networkx as nx

n = 16
I = tuple(range(n))
T = tuple(combinations(I, 2))
fac = factorial(n)

def partitions(k, top):
    if k == 0:
        yield ()
    for h in range(min(k, top), 0, -1):
        for p in partitions(k-h, h):
            yield (h,)+p

parts = list(partitions(n, n))
even = [p for p in parts if (n-len(p)) % 2 == 0]
odd = [p for p in parts if (n-len(p)) % 2]
def full(p):
    return p+(1,)*(n-sum(p))
def size(p):
    return fac//prod(k**a*factorial(a) for k,a in Counter(p).items())
sizes = [size(p) for p in even]
idx = {p:i for i,p in enumerate(even)}
def swaps(p):
    out = Counter()
    for i,k in enumerate(p):
        rest = list(p)
        rest.pop(i)
        for h in range(1,k):
            q = tuple(sorted(rest+[h,k-h], reverse=True))
            out[q] += k-h
        for j in range(i):
            q = [v for a,v in enumerate(p) if a not in (i,j)]+[p[j]+k]
            out[tuple(sorted(q,reverse=True))] += p[j]*k
    assert sum(out.values()) == 120
    return out
columns = [swaps(p) for p in even]
eq = [[c[q] for c in columns]+[size(q)] for q in odd]
fixed = {():1,(3,):0,(2,2):0,(5,):910,(4,2):6370,(5,3):287784,
         (4,4):134813,(7,):68016,(3,3):2667}
for p,v in fixed.items():
    eq.append([int(q==full(p)) for q in even]+[v])
R,den,piv = sp.polys.matrices.DomainMatrix.from_Matrix(sp.Matrix(eq)).rref_den()
assert tuple(piv)==tuple(range(len(even)))
RR = R.to_Matrix()
z = [int(RR[i,-1])//int(den) for i in piv]
assert min(z)==0 and sum(z)==factorial(14)
assert all(sum(a*b for a,b in zip(row,z))==row[-1] for row in eq)

@lru_cache(None)
def char(beta,p):
    if not p:
        return 1
    h = p[0]
    ans = 0
    for b in beta:
        c = b-h
        if c<0 or c in beta:
            continue
        moved = tuple(sorted((c if a==b else a for a in beta),reverse=True))
        ans += (-1)**sum(c<a<b for a in beta)*char(moved,p[1:])
    return ans
betas = [tuple((p[i] if i<len(p) else 0)+n-1-i for i in I) for p in parts]
X = np.array([[char(b,p) for b in betas] for p in even],dtype=object)
dims = X[idx[full(())]].tolist()
D = lcm(*dims)
nn = len(even)
@lru_cache(None)
def pair_cap(pin):
    # Number of e with type(e)=i and type(e*pin^{-1})=j, for one fixed pin.
    hit = X[idx[full(pin)]]
    raw = (X*np.array([int(a)*(D//d) for a,d in zip(hit,dims)],dtype=object)) @ X.T
    scale = D*fac
    ans = []
    for i,row in enumerate(raw):
        rr = []
        for j,v in enumerate(row):
            a,r = divmod(int(v)*sizes[i]*sizes[j], scale)
            assert a>=0 and r==0
            rr.append(a)
        assert sum(rr)==sizes[i]
        ans.append(rr)
    return ans

def images(cs):
    p = list(I)
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i]=j
    return tuple(p)
def pack(p):
    return sum(a<<(4*i) for i,a in enumerate(p))
def typ(p):
    mask = 0
    cs = []
    for a in I:
        if mask>>a&1:
            continue
        h = 0
        while not (mask>>a&1):
            mask |= 1<<a
            a = p[a]
            h += 1
        cs.append(h)
    return tuple(sorted(cs,reverse=True))

A,B = np.asarray([(4*a,4*b) for a,b in T],dtype=np.uint64).T
def hits(v):
    w = np.uint64(v)
    d = ((w>>A)^(w>>B))&np.uint64(15)
    return (w^(d<<A)^(d<<B)).tolist()
def swap(v,a,b):
    s,t = 4*a,4*b
    d = ((v>>s)^(v>>t))&15
    return v^(d<<s)^(d<<t)
def shell(pcs,seed):
    rng = random.Random(seed)
    pin = images(pcs)
    roots = (I,pin)
    rows,flags = {},{}
    pools = [[],[]]
    for j,g in enumerate(roots):
        base = pack(g)
        for k in (4,5):
            for U in combinations(I,k):
                outside = tuple(x for x in I if x not in U)
                for tail in permutations(U[1:]):
                    c = (U[0],)+tail
                    v = base
                    for a,b in zip(c,c[1:]+c[:1]):
                        v ^= (g[a]^g[b])<<(4*a)
                    if k==4:
                        rows.setdefault(v,outside)
                    else:
                        pools[j].append(v)
                        flags[v] = flags.get(v,0)|(1<<j)
    missing = set(rows)
    chosen,frozen,owner = set(),set(),{}
    cnt = [0,0]
    def add(v,hh):
        assert v not in chosen and owner.keys().isdisjoint(hh)
        chosen.add(v)
        owner.update(dict.fromkeys(hh,v))
        missing.difference_update(hh)
        for j in (0,1):
            cnt[j] += (flags.get(v,0)>>j)&1
    for g in roots:
        v = pack(g)
        add(v,hits(v))
        frozen.add(v)
    for j,L in enumerate(pools):
        rng.shuffle(L)
        for v in L:
            if cnt[j]==910:
                break
            if v in chosen or any(cnt[k]==910 and flags[v]&(1<<k) for k in (0,1)):
                continue
            hh = hits(v)
            if owner.keys().isdisjoint(hh):
                add(v,hh)
                frozen.add(v)
    assert cnt==[910,910]
    def candidates(q):
        vs = [swap(q,a,b) for a,b in combinations(rows[q],2)]
        rng.shuffle(vs)
        return (v for v in vs if v not in flags)
    todo = sorted(missing)
    rng.shuffle(todo)
    for q in todo:
        if q in missing:
            for v in candidates(q):
                hh = hits(v)
                if owner.keys().isdisjoint(hh):
                    add(v,hh)
                    break
    stuck = set()
    for _ in range(8000):
        if not missing-stuck:
            break
        q = rng.choice(sorted(missing-stuck))
        opt = None
        for v in candidates(q):
            hh = hits(v)
            bb = {owner[h] for h in hh if h in owner}
            if frozen.isdisjoint(bb) and (opt is None or len(bb)<len(opt[2])):
                opt = v,hh,bb
                if not bb:
                    break
        if opt is None:
            stuck.add(q)
            continue
        v,hh,bb = opt
        for w in bb:
            assert w not in flags
            chosen.remove(w)
            for h in hits(w):
                assert owner.pop(h)==w
                if h in rows:
                    missing.add(h)
        add(v,hh)
    assert not missing and len(owner)==120*len(chosen)
    digest = sha256("\n".join(f"{v:016x}" for v in sorted(chosen)).encode()).hexdigest()
    assert digest==("3afefae052ac08914c43d71838f0134fcb8561cc117290d5fbcfcdf490a7c5d2" if seed==1600
                    else "702e929999f2a30b8ef1d32b0be2fe0596fcb0e1b3b757ed63e338a18809d2a4")
    inv = tuple(pin.index(i) for i in I)
    counts = Counter()
    for v in chosen:
        e = tuple((v>>(4*i))&15 for i in I)
        counts[idx[typ(e)],idx[typ(tuple(inv[b] for b in e))]] += 1
    return counts

# K[k][i]: number of type-i even permutations forbidden by one
# selected center of type k (including that center itself).
K = [[int(i==k) for i in range(nn)] for k in range(nn)]
for h in ((3,),(2,2)):
    P = pair_cap(h)
    for k in range(nn):
        for i in range(nn):
            a,r = divmod(P[i][k]*size(full(h)),sizes[k])
            assert r==0
            K[k][i] += a
assert all(sum(rr)==1+size(full((3,)))+size(full((2,2))) for rr in K)

def flow(left,right,cap):
    G = nx.DiGraph()
    for i,a in enumerate(left):
        if a:
            G.add_edge(-1,i,capacity=a)
    for j,b in enumerate(right):
        if b:
            G.add_edge(nn+j,-2,capacity=b)
    for i,a in enumerate(left):
        if a:
            for j,b in enumerate(right):
                if b and cap[i][j]:
                    G.add_edge(i,nn+j,capacity=min(a,b,cap[i][j]))
    v,f = nx.maximum_flow(G,-1,-2,flow_func=nx.algorithms.flow.dinitz)
    H = {(i,j):value for i in range(nn) for k,value in f.get(i,{}).items()
         if nn<=k<2*nn and value for j in (k-nn,)}
    assert all(0<a<=cap[i][j] for (i,j),a in H.items())
    assert sum(H.values())==v
    if v==sum(left):
        assert [sum(H.get((i,j),0) for j in range(nn)) for i in range(nn)]==left
        assert [sum(H.get((i,j),0) for i in range(nn)) for j in range(nn)]==right
    return v,len(H)

for seed,pcs in [(1600,((0,1,2,3,4),)),(1601,((0,1,2,3),(4,5)))]:
    counts = shell(pcs,seed)
    P = pair_cap(tuple(map(len,pcs)))
    m0 = [sum(counts[i,j] for j in range(nn)) for i in range(nn)]
    m1 = [sum(counts[i,j] for i in range(nn)) for j in range(nn)]
    L = [a-b for a,b in zip(z,m0)]
    R = [a-b for a,b in zip(z,m1)]
    assert min(L+R)==0 and sum(L)==sum(R)
    for p in [(),(3,),(2,2),(4,2),(5,)]:
        assert L[idx[full(p)]]==R[idx[full(p)]]==0
    assert all(counts[i,j]<=P[i][j] for i,j in counts)
    cap = [[a-counts[i,j] for j,a in enumerate(row)] for i,row in enumerate(P)]
    target = sum(L)
    v,nz = flow(L,R,cap)
    print("pin",tuple(map(len,pcs)),"fixed shell",sum(m0),"unassigned target",target,
          "ordinary class flow",v,"positive completion cells",nz,flush=True)
    # Subtract a rigorous upper bound on the number conflicting with any
    # shell center in each cell. Failure of this stronger test is inconclusive.
    bad = [[sum(m[k]*K[k][i] for k in range(nn)) for i in range(nn)] for m in (m0,m1)]
    safe = [[max(0,P[i][j]-min(bad[0][i],bad[1][j])) for j in range(nn)] for i in range(nn)]
    v,nz = flow(L,R,safe)
    print("guaranteed shell-compatible capacity flow",v,"deficit",target-v,
          "positive completion cells",nz,flush=True)
```
