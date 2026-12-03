```python
from collections import Counter
import networkx as nx
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def decode(s):
    g = nx.from_graph6_bytes(s.encode())
    assert nx.is_connected(g)
    return tuple(sum(1<<j for j in g[i]) for i in range(len(g)))

def paths(H, limit):
    L = [[] for _ in range(limit+1)]
    def walk(v,a,w,blocked,k):
        closed = blocked | H[v] | (1<<v)
        L[k].append((a,w^a,w,closed))
        if k<limit:
            for t in bits(H[v] & ~blocked):
                walk(t,a,w|(1<<t),closed,k+1)
    for i in range(len(H)):
        walk(i,1<<i,1<<i,0,1)
    return L

def traces(H):
    n = len(H)
    N = 1<<n
    allrows = (1<<N)-1
    yes = [(allrows//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]
    no = [allrows^z for z in yes]
    L = paths(H,6)
    assert not L[6]
    def exclude(ans,rules):
        for on,off in rules:
            rows = allrows
            for i in bits(on):
                rows &= yes[i]
            for i in bits(off):
                rows &= no[i]
            ans &= ~rows
        return ans
    root = exclude(allrows^1,{(a,b) for a,b,_,_ in L[4]})
    bad = {(a,b) for a,b,_,_ in L[5]}
    for i,j in [(1,4),(2,3)]:
        for a,b,_,closed in L[i]:
            for c,d,w,_ in L[j]:
                if not closed&w:
                    bad.add((a|c,b|d))
    free = exclude(root,bad)
    def indices(x):
        return np.flatnonzero(np.unpackbits(
            np.frombuffer(x.to_bytes((N+7)//8,"little"),dtype=np.uint8),
            bitorder="little")[:N])
    return indices(free),indices(root^free),[len(z) for z in L[1:]]

def tables(H):
    n = len(H)
    cl = [a|(1<<i) for i,a in enumerate(H)]
    tabs=[]
    for h in range(0,n,8):
        tab=[0]*256
        for z in range(1,256):
            b=z&-z
            i=h+b.bit_length()-1
            tab[z]=tab[z^b] | (cl[i] if i<n else 0)
        tabs.append(np.asarray(tab,dtype=np.uint32))
    return cl,tabs

def batch(H,S,cl,tabs,fixed):
    # Rows are traces; the last cop location is x. Robber masks only index K.
    n=len(H)
    m=n+1
    F=(1<<n)-1
    B=len(S)
    c=np.empty((B,m),dtype=np.uint32)
    c[:,:n]=cl
    c[:,n]=S
    hit=((S[:,None]>>np.arange(n,dtype=np.uint32))&1).astype(bool)
    if fixed:
        safe=np.uint32(F)&~(c|S[:,None])
    else:
        safe=np.uint32(F)&~(c[:,:,None]|c[:,None,:])
    E=safe.copy()
    steps=np.zeros(B,dtype=int)
    def step(Q):
        # Universal quantifier over legal destinations of the cop on axis 1.
        T=np.empty_like(Q)
        ex=(None,)*(Q.ndim-2)
        for i in range(n):
            T[:,i]=np.bitwise_and.reduce(Q[:,list(bits(cl[i]))],axis=1)
            T[:,i] &= np.where(hit[:,i][(slice(None),)+ex],Q[:,n],np.uint32(F))
        T[:,n]=Q[:,n]
        for i in range(n):
            T[:,n] &= np.where(hit[:,i][(slice(None),)+ex],Q[:,i],np.uint32(F))
        return T
    while True:
        reply=np.zeros_like(E)
        for h,tab in enumerate(tabs):
            reply |= tab[(E>>(8*h))&255]
        new=step(reply)
        if not fixed:
            new=step(new.swapaxes(1,2)).swapaxes(1,2)
        new &= safe
        changed=(new!=E).reshape(B,-1).any(axis=1)
        if not changed.any():
            break
        steps += changed
        E=new
    nonempty=(E!=0).reshape(B,-1)
    assert np.array_equal(nonempty.any(axis=1),nonempty.all(axis=1))
    return nonempty.all(axis=1),steps

seeds=[
    'QI{GhJBp@CaIAJDIAtGhQDIWSgO','QI{GhJBp@CaIAJDIAtGlRDi?SgO',
    'QI{GhJBp@CaIAJDiAdGhPDiSSh?','Q~CiSMGPHDAJWWISDiHQaISWhOO',
    'Q~CiSMGPHDAJWWISDiHYbJS?hOO','Q~CiSMGPHDAJWWJSDIHQ`JSShP?'
]
total=Counter()
for text in seeds:
    H=decode(text)
    n=len(H)
    free,other,pc=traces(H)
    cl,tabs=tables(H)
    stat=Counter()
    depth=Counter()
    hardest=None
    for ok6,models in [(True,free),(False,other)]:
        for start in range(0,len(models),96):
            S=models[start:start+96].astype(np.uint32)
            evade,d=batch(H,S,cl,tabs,False)
            evade_fixed,_=batch(H,S,cl,tabs,True)
            for s,e,r,f in zip(S,evade,d,evade_fixed):
                key=(bool(ok6),bool(e),bool(f))
                stat[key]+=1
                depth[int(r)]+=1
                if hardest is None or r>hardest[0]:
                    hardest=(int(r),int(s),bool(ok6))
                if e and stat[key]<=3:
                    s=int(s)
                    J=tuple(a|(((s>>i)&1)<<n) for i,a in enumerate(H))+(s,)
                    L=paths(J,6)
                    assert not any(a==1<<n for a,_,_,_ in L[5])
                    assert (not L[6])==ok6
                    print("ROOTED FAILURE",text,"S",list(bits(s)),
                          "ordered P6s",len(L[6]),flush=True)
    total.update(stat)
    print(text,"core path census",pc,"(J P6-free, two evade, fixed guard evade):",
          dict(stat),"strict deletion rounds",dict(depth),
          "hardest (rounds,S bitmask,P6-free)",hardest,flush=True)
print("totals",dict(total))
```
