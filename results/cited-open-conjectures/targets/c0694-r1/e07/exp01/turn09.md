```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import factorial, prod, lcm
import random, base64, zlib
import networkx as nx
import numpy as np
import sympy as sp

exact = {
1600: "c-muNpbgk0N*i;zB@pa)%#@qQ#YUb!V^#!v4m<JsiWxD*N(i`N9g;sqki^Rv=nvk>GZLjvq>G6pb6c)J=pP>#7-ndb=QaUHgxjLlQRdId0SpXFJt6Ex$BBqnaZIuPlMwo<4|Y98{LuJMU|{G&5?AF#RcFpd`*^)CLK|~Ckn-zPD&*HXGQ;923xa);g#2oWCAohf;0Avj`L%BV^6M;7;_|Cl6KVN%$pZ+z{yhUjwibDA+Zupy+mzK5rn3+RhBPk-+klAtnuaC6nn3lL`C-@d1DaoDqEX9U^!%!els*6jy(u&",
1601: "c-muNpbfarL!3GlPSVU3WJj=D7>U>Sh#SFvz=dGju~6<;BPIwP!-QSFiWR|@LsF9tWglh3Z+-%l{>IF}fb3i!G<Dnzv<F_xh*M{s&PbBE`ez`tzbYfcDiPxK1w<p*8tf1|-$XDlaCl%>KSv)^%y$EV%^nX8+cIFhnL^lG^Rb(?02<(RIzY9e2=Oj!28KJb3=F%cK;>hx>%Srfp=C1}7($_9{RRvSSJBc#4h!w$)tkutYRW;Hxo?sDvVnvoQHJE62&DY#Muo62gXX(H9Qm~eDZk1isj-K$CE4+t-vOo7(DG|2nmRr@<X4*|#HqWVL|T3oI}f3s%P=wsi4w1GLjr>Ri5X&NRyYF#zc+UEwpj9O_a+4UF*Ltwl>o!t48m3{z+pEuO(g^K>u01gCejYb2j<uB(;$4+XzcnmB_VW12BPeJu7jCh4<bc6032U9%m"}
I = tuple(range(16))
T = tuple(combinations(I,2))
a0,a1 = np.asarray(T).T
A,B = (4*a0).astype(np.uint64),(4*a1).astype(np.uint64)

def images(cs):
    p = list(I)
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i] = j
    return tuple(p)

def pack(p):
    return sum(a<<(4*i) for i,a in enumerate(p))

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
    rows,flags,pools = {},{},[[],[]]
    for j,g in enumerate((I,pin)):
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
    for g in (I,pin):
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
    assert not missing and cnt==[910,910] and len(owner)==120*len(chosen)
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
    seen = (1<<s)-1
    key = []
    for i in range(s):
        a,d = p[i],0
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
def register(table,p,s,m):
    k = orbit(p,s)
    if k in table:
        table[k][1] += m
    else:
        table[k] = [p,m]

for seed,pcs in [(1600,((0,1,2,3,4),)),(1601,((0,1,2,3),(4,5)))]:
    chosen = shell(pcs,seed)
    pt = tuple(map(len,pcs))
    s = sum(pt)
    pin = images(pcs)
    inv = tuple(pin.index(i) for i in I)
    def relative(p):
        return tuple(inv[a] for a in p)
    E,Q = {},{}
    H = np.zeros((nn,nn),dtype=np.int64)
    for v in sorted(chosen):
        register(E,tuple((v>>(4*i))&15 for i in I),s,1)
    for e,m in E.values():
        H[idx[typ(e)],idx[typ(relative(e))]] += m
        for q in step(e):
            register(Q,q,s,m)
    W = np.zeros_like(H)
    for q,m in Q.values():
        np.add.at(W,(destinations(q),destinations(relative(q))),m)
    assert W.sum()==120**2*len(chosen) and np.all(W>=120*H)
    P = pair_sizes(pt)
    safe = np.maximum(0,P-H-(W-120*H)//2)
    small = [idx[full(t)] for t in ((3,3),(3,2,2))]
    C = np.frombuffer(zlib.decompress(base64.b85decode(exact[seed])),dtype="<u4").reshape(4,nn)
    assert np.array_equal(C[:2,small],C[2:,small].T)
    for k,i in enumerate(small):
        assert np.all(safe[i,:]<=C[k]) and np.all(C[k]+H[i,:]<=P[i,:])
        assert np.all(safe[:,i]<=C[k+2]) and np.all(C[k+2]+H[:,i]<=P[:,i])
    for k,i in enumerate(small):
        safe[i,:],safe[:,i] = C[k],C[k+2]
    L = np.asarray(z)-H.sum(axis=1)
    R = np.asarray(z)-H.sum(axis=0)
    assert min(min(L),min(R))==0 and L.sum()==R.sum()==factorial(14)-len(chosen)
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
    print("pin",pt,"fixed",len(chosen),"residual integral flow",value,"deficit",int(L.sum())-value,
          "positive residual cells",np.count_nonzero(Y),flush=True)
    if value==L.sum():
        assert (Y+H).sum(axis=0).tolist()==(Y+H).sum(axis=1).tolist()==z
        print("all 118 center marginals at each root matched; flow SHA256 (118x118 LE uint64)",
              sha256(Y.astype("<u8").tobytes()).hexdigest(),flush=True)
    else:
        print("unfilled left",[(even[i],int(v)) for i,v in enumerate(L-Y.sum(axis=1)) if v],
              "unfilled right",[(even[j],int(v)) for j,v in enumerate(R-Y.sum(axis=0)) if v],flush=True)
```
