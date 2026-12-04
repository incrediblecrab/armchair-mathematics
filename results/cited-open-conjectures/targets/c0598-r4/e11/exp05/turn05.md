```python
import itertools as I
from collections import Counter
import numpy as np

def bit(i): return 1 << i
def ids(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
def mask(js): return sum(bit(j) for j in js)
def norm(v):
    a=next(x for x in v if x%3)
    return tuple((a*x)%3 for x in v)
P=sorted({norm(v) for v in I.product(range(3),repeat=6) if 1<=sum(x!=0 for x in v)<=3})
n=len(P); assert n==116
def sym(x,y): return sum(x[j]*y[j+1]-x[j+1]*y[j] for j in (0,2,4))%3
A=[mask(j for j,y in enumerate(P) if sym(x,y)) for x in P]
ALL=(1<<n)-1
def ix(v): return P.index(norm(v))
cy=list(map(ix,[(1,0,0,0,0,0),(0,1,0,1,0,0),(0,0,1,0,0,0),
                (0,0,0,1,0,0),(1,0,2,0,0,0),(0,1,0,0,1,0)]))
z=ix((0,0,0,0,1,0)); g=ix((0,0,1,0,0,1))
def cm(p): return sum(bool(A[p]&bit(q))<<j for j,q in enumerate(cy))
assert all(bool(A[p]&bit(q))==((i-j)%6 in (1,5))
           for i,p in enumerate(cy) for j,q in enumerate(cy))
assert [j for j in range(n) if cm(j)==0]==[z] and cm(g)==42 and A[z]&bit(g)
B=mask(cy+[z,g])
def obstructions(root,U,limit,compat):
    def dfs(first,last,extra,room,avail,k):
        if k==6:
            if first<last: yield extra
            return
        cand=avail&A[last]
        if not room: cand&=root
        later=avail&~A[last]
        for j in ids(cand):
            b=bit(j); opt=not bool(b&root)
            yield from dfs(first,j,extra|(b if opt else 0),room-opt,
                           later&~b&compat[j],k+1)
    for p in ids(U):
        b=bit(p); opt=not bool(b&root)
        if opt<=limit:
            yield from dfs(p,p,b if opt else 0,limit-opt,(U^b)&compat[p],1)

full=[ALL]*n
F1=set(obstructions(B,ALL,1,full))
assert 0 not in F1
U=ALL
for h in F1: U &= ~h
F2=set(obstructions(B,U,2,full))
assert all(h.bit_count()==2 for h in F2)
compat=[U]*n
for h in F2:
    p,q=ids(h); compat[p]&=~bit(q); compat[q]&=~bit(p)
F34=set(obstructions(B,U,4,compat))
assert all(3<=h.bit_count()<=4 for h in F34)
print("ternary forced root: universe",n,"individually allowed",U.bit_count(),
      "residual pairs",len(F2),"pair-compatible residual triples/quads",
      sorted(Counter(h.bit_count() for h in F34).items()),flush=True)
cases=[]
for p,q in I.combinations(ids((U&~B)&A[z]),2):
    ms={42,cm(p),cm(q)}
    if len(ms)==3 and ms-{9,18,36,21,42} and compat[p]&bit(q):
        cases.append((p,q))
print("three-distinct mixed seeds",len(cases),"mask pairs",
      len({tuple(sorted((cm(p),cm(q)))) for p,q in cases}),flush=True)

def W(S,D,edges,root):
    ps=list(ids(D)); cs=list(ids(S)); m=len(ps); size=len(cs)
    ix={p:j for j,p in enumerate(ps)}
    cl=[mask(ix[q] for q in ids((edges[p]|bit(p))&D)) for p in ps]
    moves=[[j for j,q in enumerate(cs) if q==p or A[p]&bit(q)] for p in cs]
    nc=(m+63)//64; low=(1<<64)-1
    safe=[((1<<m)-1)^cl[ix[p]] for p in cs]
    sf=np.array([[(v>>(64*t))&low for t in range(nc)] for v in safe],dtype=np.uint64)
    w=sf[:,None,None,:]&sf[None,:,None,:]&sf[None,None,:,:]
    rows=tuple(np.array(j) for j in zip(*I.combinations_with_replacement(range(size),3)))
    rt=tuple(cs.index(p) for p in root[:3]); ri=ix[root[3]]
    lut=np.zeros(((m+7)//8,256,nc),dtype=np.uint64)
    for j,l in enumerate(lut):
        for y in range(1,256):
            b=y&-y; u=j*8+b.bit_length()-1
            v=cl[u] if u<m else 0
            l[y]=l[y-b]|np.array([(v>>(64*t))&low for t in range(nc)],np.uint64)
    hist=[]
    while True:
        t=w[rows]
        hist.append((int(np.count_nonzero(np.any(t!=0,axis=-1))),
                     sum(int(v).bit_count() for v in t.flat),
                     int((int(w[rt+(ri//64,)])>>(ri%64))&1)))
        if not hist[-1][0]: break
        d=np.zeros_like(w)
        for j,l in enumerate(lut):
            d |= l[((w[...,j//8]>>(8*(j%8)))&255).astype(np.uint8)]
        for axis in range(3):
            a=np.moveaxis(d,axis,0); o=np.empty_like(a)
            for i,nb in enumerate(moves): o[i]=np.bitwise_and.reduce(a[nb],axis=0)
            d=np.moveaxis(o,0,axis)
        new=w&d
        if np.array_equal(new,w): break
        w=new
    return hist

rt=(cy[1],cy[2],cy[3],cy[5])
def domain(p,q):
    b=bit(p); c=bit(q); S=B|b|c
    D=compat[p]&compat[q]
    for j in ids(D&~S):
        if b|c|bit(j) in F34: D^=bit(j)
    e=[A[j]&compat[j]&D for j in range(n)]
    for j,k in I.combinations(ids(D&~S),2):
        f=bit(j)|bit(k)
        if f|b in F34 or f|c in F34 or f|b|c in F34:
            e[j]&=~bit(k); e[k]&=~bit(j)
    return S,D,e
rng=np.random.default_rng(20261205)
stats=Counter(); sizes=[]; stubborn=[]
for p,q in cases:
    S,D,adj=domain(p,q)
    h=W(S,D,adj,rt)
    sizes.append(D.bit_count())
    stats['some fixed row']+=bool(h[-1][0])
    stats['all fixed rows nonempty']+=h[-1][0]==220
    stats['root survives']+=h[-1][2]
    stats['max deletion rounds']=max(stats['max deletion rounds'],len(h)-1)
    if h[-1][2] or h[-1][0]==220: stubborn.append((p,q,h))
print("universal ternary seed-cop tests: domain range",(min(sizes),max(sizes)),
      "outcomes",dict(stats),"first surviving relaxation",stubborn[:1],flush=True)

def pathcheck(G):
    def dfs(p,avail,k):
        if k==6: return True
        later=avail&~A[p]
        return any(dfs(q,later&~bit(q),k+1) for q in ids(A[p]&avail))
    return any(dfs(p,G^bit(p),1) for p in ids(G))

targets=Counter(); orders=Counter(); tested=set(); short=Counter(); worst=None
for idx in rng.permutation(len(cases))[:min(48,len(cases))]:
    p,q=cases[int(idx)]
    S,D,e=domain(p,q)
    for target in (20,26,32):
        G=S
        for j in rng.permutation(list(ids(D&~S))):
            j=int(j)
            if G&~compat[j] or not G&A[j]: continue
            if not pathcheck(G|bit(j)): G|=bit(j)
            if G.bit_count()==target: break
        if G.bit_count()<20:
            short[G.bit_count()]+=1; continue
        if G in tested: continue
        tested.add(G); orders[G.bit_count()]+=1
        assert not pathcheck(G)
        h=W(G,G,A,rt)
        targets['some fixed row']+=bool(h[-1][0])
        targets['root survives']+=h[-1][2]
        targets['max deletion rounds']=max(targets['max deletion rounds'],len(h)-1)
        if worst is None or (len(h),G.bit_count())>worst[:2]:
            worst=(len(h),G.bit_count(),list(ids(G)),h)
        if h[-1][0]: print("exact nonempty fixed rows",list(ids(G)),h,flush=True)
print("distinct connected 20-32-point graphs by order",sorted(orders.items()),"short trials",sorted(short.items()),
      "unrestricted W3",dict(targets),"longest example (lex normalized ternary indices)",worst)
```
