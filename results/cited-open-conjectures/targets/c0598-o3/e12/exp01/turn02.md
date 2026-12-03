```python
from itertools import combinations_with_replacement
from math import comb
import numpy as np

def build(masks):
    # Seven clique vertices, each with a private bag. Bag 0 contains the
    # nonisolated core, bag 1 the zero pin, and bags 2..6 one vertex each.
    # Every pin is a distinguished vertex of its own induced C6.
    h = [set() for _ in range(6 + len(masks))]
    def edge(g,u,v):
        g[u].add(v); g[v].add(u)
    for i in range(6):
        edge(h,i,(i+1)%6)
    for i,m in enumerate(masks,6):
        for j in range(i):
            if m >> j & 1:
                edge(h,i,j)
    p = len(h)
    s = 6*p
    g = [set() for _ in range(s+12)]
    for i in range(p):
        for t in range(6):
            edge(g,6*i+t,6*i+(t+1)%6)
            edge(g,6*i+t,s+int(i==p-1))
        for j in h[i]:
            if j<i:
                for t in range(6):
                    for u in range(6):
                        edge(g,6*i+t,6*j+u)
    for i in range(7):
        for j in range(i):
            edge(g,s+i,s+j)
        if i>=2:
            edge(g,s+i,s+7+i-2)
    return g,h,s

def bits(s):
    return sum(1<<x for x in s)

def induced_paths(g,k):
    n=len(g); adj=list(map(bits,g))
    # Count both orientations, excluding previous vertices and their neighbors.
    def extend(v,legal,left):
        z=adj[v]&legal
        if left==1:
            return z.bit_count()
        nxt=legal&~(adj[v]|(1<<v))
        total=0
        while z:
            b=z&-z; z-=b
            total+=extend(b.bit_length()-1,nxt,left-1)
        return total
    t=sum(extend(v,((1<<n)-1)^(1<<v),k-1) for v in range(n))
    assert t%2==0
    return t//2

def fp3(g):
    n=len(g); words=(n+63)//64
    hood=[sorted({i}|a) for i,a in enumerate(g)]
    full=(1<<n)-1
    def pack(x):
        return [(x>>(64*j))&((1<<64)-1) for j in range(words)]
    safe=np.array([pack(full^bits(h)) for h in hood],dtype=np.uint64)
    w=safe[:,None,None,:]&safe[None,:,None,:]&safe[None,None,:,:]
    i,j,k=np.array(list(combinations_with_replacement(range(n),3))).T
    pc=np.array([t.bit_count() for t in range(256)],dtype=np.uint8)
    lut=np.zeros(((n+7)//8,256,words),dtype=np.uint64)
    for t in range(n):
        pos=np.arange(256)&(1<<(t%8))!=0
        lut[t//8,pos,:]|=np.array(pack(bits(hood[t])),dtype=np.uint64)
    history=[]
    while True:
        canonical=w[i,j,k]
        history.append((int(pc[canonical.view(np.uint8)].sum()),
                        int(np.any(canonical,axis=-1).sum())))
        if not history[-1][0]:
            break
        # Legal robber replies, followed by universal quantification over
        # each cop's closed neighborhood independently.
        wb=w.astype('<u8',copy=False).view(np.uint8)
        d=np.zeros_like(w)
        for t in range(len(lut)):
            d |= lut[t,wb[...,t]]
        for ax in range(3):
            a=np.ascontiguousarray(np.moveaxis(d,ax,0))
            b=np.empty_like(a)
            for x,h in enumerate(hood):
                b[x]=np.bitwise_and.reduce(a[h],axis=0)
            d=np.moveaxis(b,0,ax)
        new=w&d
        if np.array_equal(new,w):
            break
        w=new
    return comb(n+2,3),history

for name,masks in [('empty',[42,64,164,146,137,0]),
                   ('even',[42,85,242,489,0])]:
    g,h,s=build(masks)
    reached={0}; todo=[0]
    while todo:
        for v in g[todo.pop()]-reached:
            reached.add(v); todo.append(v)
    assert len(reached)==len(g)
    states=0
    for a,b in combinations_with_replacement(range(len(h)),2):
        deleted={6*a,6*b}|g[6*a]|g[6*b]
        for r in range(len(h)):
            if r in {a,b}|h[a]|h[b]:
                continue
            hole=set(range(6*r,6*r+6))
            assert not deleted&hole and all(len(g[v]&hole)==2 for v in hole)
            states+=1
    print(name,"order",len(g),"edges",sum(map(len,g))//2,
          "pin pair/robber states with hole THROUGH robber",states,
          "P6 subsets",induced_paths(g,6),flush=True)
    total,hist=fp3(g)
    print("openings",total,"unrestricted (retained states, nonempty openings)",hist,
          flush=True)
```
