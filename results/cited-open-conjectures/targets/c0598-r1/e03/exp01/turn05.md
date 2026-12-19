```python
from itertools import combinations, permutations, product, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np

# Tighten the earlier search: an existing reply counts only if it survives
# the fixed point in which ANY admissible jump to a fresh vertex wins instantly.
# This gives the robber extra power, so an empty row certifies impossibility
# even for induced supergraphs of unbounded order.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

start=(((0,1,2),4),((1,2,3),5),((0,2,3),6),((0,1,3),7))
def seed(k):
    g=[0]*8
    for u,v in [(0,1),(1,2),(2,3),(3,4),(0,5),(1,6),(2,7),(4,5),(4,6),(4,7)]+[
            e for j,e in enumerate(((5,6),(5,7),(6,7))) if k>>j&1]:
        g[u]|=1<<v
        g[v]|=1<<u
    return tuple(g)
def add(g,m):
    return tuple(x|((m>>i&1)<<len(g)) for i,x in enumerate(g))+(m,)

p4=tuple(combinations(range(4),2))
p5=tuple(combinations(range(5),2))
bad4,bad5={},{}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    e={tuple(sorted(t)) for t in zip(p,p[1:])}
    code=lambda ps: sum((v in e)<<j for j,v in enumerate(ps))
    proj=lambda n,v: sum(((i,v) in e)<<i for i in range(n))
    bad4.setdefault((code(p4),proj(4,4)),set()).add((proj(4,5),int((4,5) in e)))
    bad5.setdefault(code(p5),set()).add(proj(5,5))
def sub(g,s,p):
    return sum((g[s[i]]>>s[j]&1)<<k for k,(i,j) in enumerate(p))
def roottypes(g):
    tests=[(s,bad5.get(sub(g,s,p5),())) for s in combinations(range(8),5)]
    return np.array([m for m in range(256) if all(
        sum((m>>v&1)<<j for j,v in enumerate(s)) not in b for s,b in tests if b)],dtype=np.uint64)

class Types:
    def __init__(self,g,X):
        self.g,self.X=g,X
        self.U=(1<<len(X))-1
        self.P=[int.from_bytes(np.packbits((X>>i&1).astype(np.uint8),
                 bitorder='little').tobytes(),'little') for i in range(len(g))]
        self.Q=[self.U^t for t in self.P]
        self.fours=None
    def child(self,m):
        n=len(self.g)
        P,Q=self.P,self.Q
        if self.fours is None:
            self.fours=[(s,sub(self.g,s,p4)) for s in combinations(range(n),4)]
        ban=[0,0]
        for (a,b,c,d),code in self.fours:
            i=(m>>a&1)|((m>>b&1)<<1)|((m>>c&1)<<2)|((m>>d&1)<<3)
            for j,h in bad4.get((code,i),()):
                ban[h]|=(P if j&1 else Q)[a]&(P if j&2 else Q)[b]&(P if j&4 else Q)[c]&(P if j&8 else Q)[d]
        def select(b):
            data=(self.U^b).to_bytes((len(self.X)+7)//8,'little')
            return self.X[np.unpackbits(np.frombuffer(data,dtype=np.uint8),
                                        bitorder='little',count=len(self.X)).view(np.bool_)]
        Y=np.concatenate((select(ban[0]),select(ban[1])|(1<<n)))
        return Types(add(self.g,m),Y)

@lru_cache(None)
def geom(n):
    C=list(combinations_with_replacement(range(n),3))
    ix=np.empty((n,n,n),dtype=np.int32)
    for i,d in enumerate(C):
        for p in permutations(d): ix[p]=i
    return C,ix

def optimistic(F,external=True):
    g=F.g
    n=len(g)
    N=[t|1<<v for v,t in enumerate(g)]
    C,ix=geom(n)
    U=(1<<n)-1
    safe=np.array([U&~(N[a]|N[b]|N[c]) for a,b,c in C],dtype=np.uint64)
    E=np.zeros(len(C),dtype=np.uint64)
    Q,P=F.Q,F.P
    if external:
        for i,(a,b,c) in enumerate(C):
            t=Q[a]&Q[b]&Q[c]
            E[i]=sum(1<<r for r in range(n) if t&P[r])
    extended=E[ix]
    S=safe[ix]
    nb=[list(bits(z)) for z in N]
    tables=[]
    for j in range(0,n,8):
        tab=[0]*256
        for m in range(1,256):
            v=(m&-m).bit_length()-1+j
            tab[m]=tab[m&(m-1)]|(N[v] if v<n else 0)
        tables.append(np.array(tab,dtype=np.uint64))
    versions=1
    while True:
        touch=extended.copy()
        for j,t in enumerate(tables):
            touch|=t[(S>>(8*j)&255).astype(np.uint8)]
        for ax in range(3):
            z=np.moveaxis(touch,ax,0)
            touch=np.moveaxis(np.stack([np.bitwise_and.reduce(z[vs],axis=0) for vs in nb]),0,ax)
        T=S&touch
        if np.array_equal(T,S): break
        S=T
        versions+=1
    return {d:int(S[d]) for d in C},versions

class Stop(Exception): pass
for mask in [2,7,0,1,3,4,6]:
    begin=monotonic()
    stop=begin+(108 if mask in [2,7] else 8)
    counts=Counter()
    example={}
    maxX=[0]
    def visit(F,req,history):
        if monotonic()>stop: raise Stop
        n=len(F.g)
        maxX[0]=max(maxX[0],len(F.X))
        if len(F.X)>180000:
            counts[n,'type cutoff']+=1
            return
        S,versions=optimistic(F)
        if any(not (S[c]>>r&1) for c,r in req):
            counts[n,'fixed-point contradiction']+=1
            return
        N=[v|1<<i for i,v in enumerate(F.g)]
        @lru_cache(None)
        def moves(c):
            return sorted({tuple(sorted(x)) for x in product(*(bits(N[i]) for i in c))})
        @lru_cache(None)
        def external(d):
            a,b,c=d
            return F.Q[a]&F.Q[b]&F.Q[c]
        req=set(req)
        queue=sorted(req)
        forced=[]
        amb=[]
        for cops,r in queue:
            for d in moves(cops):
                old=N[r]&S[d]
                if any((d,s) in req for s in bits(old)): continue
                fresh=F.P[r]&external(d)
                assert old or fresh
                if old and not fresh and old&(old-1)==0:
                    state=(d,old.bit_length()-1)
                    req.add(state)
                    queue.append(state)
                else:
                    t=(old.bit_count()+fresh.bit_count(),r,d,cops,old,fresh)
                    (amb if old else forced).append(t)
        if forced:
            size,r,d,cops,old,fresh=min(forced)
        else:
            amb=[t for t in amb if not any((t[2],s) in req for s in bits(t[4]))]
            if not amb:
                counts[n,'closed']+=1
                fixed,it=optimistic(F,False)
                print("CLOSED",mask,F.g,"fixed point",it,sum(map(bool,fixed.values())),len(fixed),flush=True)
                return
            size,r,d,cops,old,fresh=min(amb)
        if n>=27:
            counts[n,'order cutoff']+=1
            example.setdefault('cutoff',(history,(cops,r,d,size)))
            return
        counts[n,'branch']+=1
        for s in bits(old):
            visit(F,req|{(d,s)},history+((r,d,'old'+str(s)),))
        for t in bits(fresh):
            m=int(F.X[t])
            visit(F.child(m),req|{(d,n)},history+((r,d,m),))
    timed=False
    try:
        g=seed(mask)
        visit(Types(g,roottypes(g)),start,())
    except Stop:
        timed=True
    print("mask",mask,"timed out",timed,"seconds",round(monotonic()-begin,2),
          "max types",maxX[0],"counts",sorted(counts.items()),"examples",example,flush=True)
```
