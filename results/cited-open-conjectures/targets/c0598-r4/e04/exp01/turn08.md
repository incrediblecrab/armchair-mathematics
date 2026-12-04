```python
from itertools import combinations, combinations_with_replacement
from functools import reduce, lru_cache
from operator import or_, and_
from collections import Counter
import time

# Study the case where FOUR is the minimum number of biclique vertices
# covering C4. Thus even an unnamed biclique vertex hits at most one
# hole vertex. The biclique itself need not have bounded size.
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def add(A,m):
    return tuple(a|((m>>i&1)<<len(A)) for i,a in enumerate(A))+(m,)

pairs=list(combinations(range(4),2))
def core(s,e):
    A=add(add((10,5,10,5),0),16)
    for i in range(4):
        A=add(A,(1<<i)|48|sum(1<<(6+j) for j in range(i)
                               if e>>pairs.index((j,i))&1))
    sides=tuple(1<<(4+t)|sum(1<<(6+i) for i in range(4) if (s>>i&1)==t)
                for t in (0,1))
    return A,sides

@lru_cache(None)
def cols(n):
    T=(1<<(1<<n))-1
    return tuple((T//((1<<(1<<i))+1))<<(1<<i) for i in range(n))

def board(A,sides):
    n=len(A)
    full=(1<<(1<<n))-1
    col=cols(n)
    @lru_cache(None)
    def cube(t,h):
        if not t:return full
        b=t&-t
        z=col[b.bit_length()-1]
        return cube(t^b,h&~b)&(z if h&b else ~z)
    ps=[[(0,0,0)]]+[[] for _ in range(5)]
    def walk(v,U,F,h,d):
        ps[d].append((U,h,F|A[v]))
        if d<5:
            for w in bits(A[v]&~(U|F)):walk(w,U|1<<w,F|A[v],h,d+1)
    for v in range(n):walk(v,1<<v,0,1<<v,1)
    def arms(l):
        return {(u|v,h,k) for j in range(l+1) for u,h,nu in ps[j]
                for v,k,nv in ps[l-j] if not (u|nu)&v}
    ok=full
    for t,h,k in arms(5):ok &= ~cube(t,h|k)
    masks=tuple(bits(ok))
    contacts=[sum(1<<(n+i) for i,m in enumerate(masks) if m>>v&1) for v in range(n)]
    ext=((1<<len(masks))-1)<<n
    @lru_cache(None)
    def face(t,h):
        if not t:return ext
        b=t&-t
        z=contacts[b.bit_length()-1]
        return face(t^b,h&~b)&(z if h&b else ~z)
    adj=[a|1<<v|contacts[v] for v,a in enumerate(A)]+[ext|m for m in masks]
    for t,h,k in arms(4):
        u,v=face(t,h),face(t,k)
        if v:
            for i in bits(u):adj[i]&=~v
    # Possible new biclique vertices must see an entire opposite side.
    choices=[(n+i,m,s) for i,m in enumerate(masks) if (m&15).bit_count()<=1
             for s in (0,1) if m&sides[1-s]==sides[1-s]]
    pot=sum(1<<i for i in {i for i,m,s in choices})
    B=sides[0]|sides[1]
    valid=(1<<len(adj))-1
    req=[]
    for i,m in enumerate(masks,n):
        if not m&B:
            if not adj[i]&pot:valid&=~(1<<i)
            else:req.append(i)
    for i in bits(valid):
        assert adj[i]>>i&1
    cube.cache_clear()
    face.cache_clear()
    return masks,adj,valid,choices,req

@lru_cache(None)
def triples(n):
    C=tuple(combinations_with_replacement(range(n),3))
    L={c:i for i,c in enumerate(C)}
    I=tuple(tuple(tuple(L[tuple(sorted((x,y,z)))] for z in range(n))
                  for y in range(n)) for x in range(n))
    return C,L,I

class Game:
    def __init__(self,A,sides):
        self.A=A
        self.n=n=len(A)
        self.C,self.L,self.I=triples(n)
        self.ms,self.adj,self.valid,self.choices,self.req=board(A,sides)
        self.closed=[tuple(bits(a|1<<i)) for i,a in enumerate(A)]
        self.W=[self.valid&~(self.adj[x]|self.adj[y]|self.adj[z]) for x,y,z in self.C]
    def settle(self):
        domain=self.valid
        n=self.n
        for d in range(100):
            adj=self.adj
            def back(w):
                z=0
                for r in bits(w):
                    z|=adj[r]
                    if z&domain==domain:break
                return z
            D=self.closed
            I=self.I
            W=self.W
            pre={w:back(w) for w in set(W)}
            Q=[pre[w] for w in W]
            T=[[[reduce(and_,(Q[I[i][y][z]] for i in D[x])) for z in range(n)]
                for y in range(n)] for x in range(n)]
            S={(x,y):[reduce(and_,(T[x][i][z] for i in D[y])) for z in range(n)]
               for x,y in combinations_with_replacement(range(n),2)}
            V=[w&reduce(and_,(S[x,y][i] for i in D[z])) for w,(x,y,z) in zip(W,self.C)]
            if V==W:return d
            self.W=V
        raise AssertionError("fixed point not reached")

def adaptive(key,budget):
    start=time.monotonic()
    A,sides=core(*key)
    P=Game(A,sides)
    P.settle()
    n=P.n
    oldidx={m:n+i for i,m in enumerate(P.ms)}
    reqmask=sum(1<<i for i in P.req)
    children=[]
    rootzero=oldidx[0]
    zoptions=[]
    for idx,m,s in P.choices:
        if not any(P.adj[idx]>>r&1 for r in P.req):continue
        side=list(sides)
        side[s]|=1<<n
        G=Game(add(A,m),side)
        ci=[G.L[c] for c in P.C]
        mp=list(range(n))+[idx]+[oldidx[v&((1<<n)-1)] for v in G.ms]
        groups=[0]*len(P.adj)
        for i,j in enumerate(mp):groups[j]|=1<<i
        relevant=[(r,groups[r]&G.adj[n]&G.valid) for r in P.req if P.adj[idx]>>r&1]
        relevant=[(r,b) for r,b in relevant if b]
        if not relevant:continue
        # Independently inspect the zero-to-zero escape after going onto d.
        for r,b in relevant:
            if r==rootzero:
                for i in bits(b):
                    escapes=G.adj[i]&groups[rootzero]&G.valid&~G.adj[n]
                    zoptions.append((m,s,escapes.bit_count()))
        children.append((G,ci,groups,relevant))
    print("key",key,"exterior masks",len(P.ms),"valid masks requiring unnamed dominator",
          len(P.req),"distinct (dominator mask,side) boards",len(children),
          "zero dominators by (hole-hit count,number of zero escape types):",
          dict(Counter(((m&15).bit_count(),e) for m,s,e in zoptions)),flush=True)
    stats=[]
    for epoch in range(10):
        old=P.W[:]
        possible=[0]*len(P.C)
        for G,ci,groups,relevant in children:
            lift={}
            for i,w in zip(ci,old):
                if w not in lift:lift[w]=reduce(or_,(groups[r] for r in bits(w)),0)
                G.W[i]&=lift[w]
            G.settle()
            proj={}
            for i,j in enumerate(ci):
                w=G.W[j]
                if w not in proj:proj[w]=sum(1<<r for r,b in relevant if w&b)
                possible[i]|=proj[w]
        P.W=[w&(~reqmask|p) for w,p in zip(old,possible)]
        learned=sum(w.bit_count()-v.bit_count() for w,v in zip(old,P.W))
        d=P.settle()
        ii=min(range(len(P.C)),key=lambda i:P.W[i].bit_count())
        stats.append((learned,d,sum(w.bit_count() for w in P.W),
                      P.C[ii],P.W[ii].bit_count(),
                      sum(bool(w>>rootzero&1) for w in P.W)))
        if P.W==old or not P.W[ii] or time.monotonic()-start>budget:break
    print("epochs (states removed by naming a dominator, subsequent ordinary horizons,"
          " surviving states, best placement, its survivor count, placements with a zero survivor)",
          stats,"seconds",round(time.monotonic()-start,1),flush=True)

keys=[(5,45),(0,45),(1,47),(5,47),(0,47),(1,63),(3,63),(5,63),(0,63)]
begin=time.monotonic()
for key in keys:
    adaptive(key,34)
    if time.monotonic()-begin>207:break
```
