```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import factorial, prod, lcm
import random
import numpy as np
import sympy as sp
import networkx as nx

I = tuple(range(16))
T = tuple(combinations(I, 2))
a0, a1 = np.asarray(T).T
A, B = (4*a0).astype(np.uint64), (4*a1).astype(np.uint64)

def images(cs):
    p = list(I)
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i] = j
    return tuple(p)

def pack(p):
    return sum(a << (4*i) for i,a in enumerate(p))

def unpack(v):
    return tuple((v >> (4*i)) & 15 for i in I)

def hits(v):
    w = np.uint64(v)
    d = ((w >> A) ^ (w >> B)) & np.uint64(15)
    return (w ^ (d << A) ^ (d << B)).tolist()

def swap(v,a,b):
    s,t = 4*a,4*b
    d = ((v >> s) ^ (v >> t)) & 15
    return v ^ (d << s) ^ (d << t)

def shell(pcs,seed):
    rng = random.Random(seed)
    rows, flags = {}, {}
    pool = [[],[]]
    roots = (I,images(pcs))
    for j,g in enumerate(roots):
        base = pack(g)
        for k in (4,5):
            for U in combinations(I,k):
                outside = tuple(x for x in I if x not in U)
                for tail in permutations(U[1:]):
                    c = (U[0],)+tail
                    v = base
                    for a,b in zip(c,c[1:]+c[:1]):
                        v ^= (g[a]^g[b]) << (4*a)
                    if k==4:
                        rows.setdefault(v,outside)
                    else:
                        pool[j].append(v)
                        flags[v] = flags.get(v,0) | (1<<j)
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
    for j,L in enumerate(pool):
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
    return chosen

def parts(n,k):
    if not n:
        yield ()
    for h in range(min(n,k),0,-1):
        for p in parts(n-h,h):
            yield (h,)+p

part = list(parts(16,16))
even = [p for p in part if len(p)%2==0]
odd = [p for p in part if len(p)%2]
idx = {p:i for i,p in enumerate(even)}
nn = len(even)
def full(p):
    return p+(1,)*(16-sum(p))
def size(p):
    return factorial(16)//prod(k**v*factorial(v) for k,v in Counter(p).items())

def cycles(p):
    seen = 0
    cs = []
    for a in I:
        if seen>>a&1:
            continue
        c = []
        while not seen>>a&1:
            c.append(a)
            seen |= 1<<a
            a = p[a]
        cs.append(c)
    return sorted(cs,key=len,reverse=True)

def typ(p):
    return tuple(map(len,cycles(p)))

def canonical_perm(t):
    cs = []
    i = 0
    for k in t:
        cs.append(tuple(range(i,i+k)))
        i += k
    return images(cs)

def step(p):
    q = list(p)
    for i,j in T:
        q[i],q[j] = q[j],q[i]
        yield tuple(q)
        q[i],q[j] = q[j],q[i]

cols = [Counter(map(typ,step(canonical_perm(t)))) for t in even]
eq = [[c[t] for c in cols]+[size(t)] for t in odd]
fixed = {():1,(3,):0,(2,2):0,(5,):910,(4,2):6370,(5,3):287784,
         (4,4):134813,(7,):68016,(3,3):2667}
for t,v in fixed.items():
    eq.append([int(p==full(t)) for p in even]+[v])
r,d,piv = sp.polys.matrices.DomainMatrix.from_Matrix(sp.Matrix(eq)).rref_den()
assert tuple(piv)==tuple(range(nn))
r = r.to_Matrix()
z = [int(r[i,-1])//int(d) for i in piv]
assert min(z)==0 and sum(z)==factorial(14)
assert all(sum(x*y for x,y in zip(row,z))==row[-1] for row in eq)

@lru_cache(None)
def char(b,t):
    if not t:
        return 1
    ans = 0
    for v in b:
        u = v-t[0]
        if u>=0 and u not in b:
            new = tuple(sorted((u if x==v else x for x in b),reverse=True))
            ans += (-1)**sum(u<x<v for x in b)*char(new,t[1:])
    return ans

betas = [tuple((p[i] if i<len(p) else 0)+15-i for i in I) for p in part]
X = np.array([[char(b,t) for b in betas] for t in even],dtype=object)
dims = X[idx[full(())]]
D = lcm(*dims)
sz = list(map(size,even))
def pair_sizes(pin):
    h = X[idx[full(pin)]]
    raw = (X*np.array([a*(D//d) for a,d in zip(h,dims)],dtype=object)) @ X.T
    P = np.empty((nn,nn),dtype=np.int64)
    for i in range(nn):
        for j in range(nn):
            v,r = divmod(raw[i,j]*sz[i]*sz[j],D*factorial(16))
            assert r==0 and v>=0
            P[i,j] = v
    assert P.sum(axis=0).tolist()==P.sum(axis=1).tolist()==sz
    return P

@lru_cache(None)
def cutjoin(t):
    M = np.full((16,16),-1,dtype=np.int64)
    for (a,b),q in zip(T,step(canonical_perm(t))):
        M[a,b] = M[b,a] = idx[typ(q)]
    return M

def destinations(p):
    cs = cycles(p)
    pos = np.argsort([a for c in cs for a in c])
    return cutjoin(tuple(map(len,cs)))[pos[a0],pos[a1]]

def orbit(p,s):
    # Conjugation by permutations fixing the pin support pointwise.
    seen = (1<<s)-1
    key = []
    for i in range(s):
        a = p[i]
        d = 0
        while a>=s:
            seen |= 1<<a
            d += 1
            a = p[a]
        key.append(16*d+a)
    lengths = []
    for i in range(s,16):
        if seen>>i&1:
            continue
        d = 0
        while not seen>>i&1:
            seen |= 1<<i
            d += 1
            i = p[i]
        lengths.append(d)
    return bytes(key+sorted(lengths))

def register(table,p,s,weight):
    k = orbit(p,s)
    if k in table:
        table[k][1] += weight
    else:
        table[k] = [p,weight]

for seed,pcs in [(1600,((0,1,2,3,4),)),(1601,((0,1,2,3),(4,5)))]:
    chosen = shell(pcs,seed)
    n = len(chosen)
    pt = tuple(map(len,pcs))
    s = sum(pt)
    pin = images(pcs)
    inv = tuple(pin.index(i) for i in I)
    def relative(p):
        return tuple(inv[a] for a in p)
    E,Q = {},{}
    H = np.zeros((nn,nn),dtype=np.int64)
    for v in sorted(chosen):
        register(E,unpack(v),s,1)
    for e,m in E.values():
        H[idx[typ(e)],idx[typ(relative(e))]] += m
        for q in step(e):
            register(Q,q,s,m)
    assert H.sum()==n and sum(m for _,m in Q.values())==120*n
    W = np.zeros_like(H)
    for q,m in Q.values():
        np.add.at(W,(destinations(q),destinations(relative(q))),m)
    assert W.sum()==120**2*n and np.all(W>=120*H)
    # A non-shell center sharing an odd hit with a shell center shares
    # at least two: an ordered factorization of (2,2) or (3) by two swaps.
    # Thus U bounds DISTINCT unavailable centers in each joint class cell.
    U = H+(W-120*H)//2
    P = pair_sizes(pt)
    safe = np.maximum(0,P-U)
    L = np.asarray(z)-H.sum(axis=1)
    R = np.asarray(z)-H.sum(axis=0)
    assert min(min(L),min(R))==0 and L.sum()==R.sum()==factorial(14)-n
    G = nx.DiGraph()
    for i in range(nn):
        if L[i]:
            G.add_edge(-1,i,capacity=int(L[i]))
        if R[i]:
            G.add_edge(nn+i,-2,capacity=int(R[i]))
    for i in range(nn):
        for j in range(nn):
            cap = int(min(safe[i,j],L[i],R[j]))
            if cap:
                G.add_edge(i,nn+j,capacity=cap)
    value,f = nx.maximum_flow(G,-1,-2,flow_func=nx.algorithms.flow.dinitz)
    Y = np.zeros_like(H)
    for i in range(nn):
        for k,v in f.get(i,{}).items():
            if nn<=k<2*nn:
                Y[i,k-nn] = v
    assert np.all(Y<=safe) and np.all(Y>=0) and Y.sum()==value
    if value==L.sum():
        assert (Y+H).sum(axis=0).tolist()==(Y+H).sum(axis=1).tolist()==z
    print("pin",pt,"shell",n,"pointwise-stabilizer occupied center/odd-hit orbits",len(E),len(Q),
          "two-step walks",int(W.sum()),"safe integral flow / deficit",value,int(L.sum())-value,
          "positive residual cells",np.count_nonzero(Y),flush=True)
    if value<L.sum():
        print("unfilled left",[(even[i],int(v)) for i,v in enumerate(L-Y.sum(axis=1)) if v],
              "unfilled right",[(even[j],int(v)) for j,v in enumerate(R-Y.sum(axis=0)) if v],flush=True)
```
