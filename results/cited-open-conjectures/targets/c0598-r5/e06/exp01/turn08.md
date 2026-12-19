```python
from itertools import combinations as cb, combinations_with_replacement as cwr, product
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def join(xs):
    a=0
    for x in xs: a|=x
    return a

def add(g,m):
    assert 0<=m<1<<len(g)
    return tuple(a|(((m>>i)&1)<<len(g)) for i,a in enumerate(g))+(m,)

def signature(g,V):
    return sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(cb(V,2)))

# Use a degree-and-connectivity recognizer independent of the path generator.
def ispath(g):
    if sorted(x.bit_count() for x in g)!=[1,1,2,2,2,2]: return False
    front=seen=1
    while front:
        front=join(g[i] for i in bits(front))&~seen
        seen|=front
    return seen==63

one=defaultdict(set)
two=defaultdict(lambda:defaultdict(set))
edges=list(cb(range(6),2))
for a in cb(range(15),5):
    g=[0]*6
    for j in a:
        v,w=edges[j]
        g[v]|=1<<w
        g[w]|=1<<v
    if ispath(g):
        one[signature(g,range(5))].add(g[5]&31)
        if g[5]&16:
            two[signature(g,range(4))][g[4]&15].add(g[5]&15)
assert sum(map(len,one.values()))==360

@lru_cache(None)
def lift(a,V):
    return sum(1<<V[i] for i in bits(a))

def model(g):
    n=len(g)
    f=(1<<n)-1
    legal=bytearray([1])*(f+1)
    for V in cb(range(n),5):
        e=[lift(a,V) for a in one.get(signature(g,V),())]
        if not e: continue
        out=f^lift(31,V)
        t=out
        while True:
            for a in e: legal[t|a]=0
            if not t: break
            t=(t-1)&out
    M=[a for a in range(f+1) if a&63 and legal[a]]
    R=[(1<<len(M))-1]*len(M)
    for V in cb(range(n),4):
        cond=two.get(signature(g,V))
        if not cond: continue
        groups=defaultdict(int)
        mask=lift(15,V)
        for i,m in enumerate(M): groups[m&mask]|=1<<i
        for a,bads in cond.items():
            forb=join(groups[lift(b,V)] for b in bads)
            if forb:
                for i in bits(groups[lift(a,V)]): R[i]&=~forb
    return M,R

A,B,D=(0,2,4),(1,3,5),(0,1,3)
cycle=tuple(1<<((v+1)%6)|1<<((v-1)%6) for v in range(6))
base=add(add(cycle,42),21|64)
req=((A,6),(B,7))

class Game:
    def __init__(self,g,parity):
        n=self.n=len(g)
        M,R=model(g)
        self.M=M
        cl=[a|1<<v for v,a in enumerate(g)]
        adj=self.adj=cl.copy()
        for i,m in enumerate(M):
            z=n+i
            adj.append(m|(R[i]<<n)|(1<<z))
            for v in bits(m): adj[v]|=1<<z
        C=self.C=list(cwr(range(n),3))
        ix=self.ix={c:i for i,c in enumerate(C)}
        self.moves=[[ix[d] for d in {tuple(sorted(h)) for h in product(*(bits(cl[v]) for v in c))}] for c in C]
        cover=[sum(1<<j for j,m in enumerate(cl+M) if m>>v&1) for v in range(n)]
        T=[((1<<len(adj))-1)&~(cover[a]|cover[b]|cover[c]) for a,b,c in C]
        if parity:
            for c,m in [(A,42),(B,21)]:
                T[ix[c]]&=sum(1<<j for j,p in enumerate(list(g)+M) if p&63==m)
        while True:
            pred=[join(adj[j] for j in bits(t)) for t in T]
            old=T
            T=T.copy()
            for i,ds in enumerate(self.moves):
                for d in ds:
                    T[i]&=pred[d]
                    if not T[i]: break
            if old==T: break
        self.T=T
    def has(self,c,r):
        return bool(self.T[self.ix[c]]&(1<<r))
    def challenges(self,req):
        out=set()
        for c,r in req:
            for d in self.moves[self.ix[c]]:
                t=self.T[d]&self.adj[r]
                if not t&((1<<self.n)-1):
                    out.add((self.C[d],tuple(self.M[i] for i in bits(t>>self.n))))
        return sorted(out,key=lambda a:(len(a[1]),a))

def oneply(g,req,parity,maxopts=5):
    G=Game(g,parity)
    if not all(G.has(c,r) for c,r in req): return ("leaf",[(c,r) for c,r in req if not G.has(c,r)])
    children={}
    candidates=[]
    for d,opts in G.challenges(req):
        if len(opts)>maxopts: break
        kept=[]
        for m in opts:
            if m not in children:
                H=Game(add(g,m),parity)
                children[m]=(all(H.has(c,r) for c,r in req),{c for c in H.C if H.has(c,len(g))})
            ok,cs=children[m]
            if ok and d in cs: kept.append(m)
        candidates.append((len(kept),len(opts),d,opts,tuple(kept)))
        if not kept: break
    return sorted(candidates)[:3]

start=monotonic()
for parity in (False,True):
    for m in (164,212,228,244):
        g=add(base,m)
        claims=req+((D,8),)
        best=oneply(g,claims,parity)
        print("parity",parity,"first reply",m,"best splits",best,"sec",round(monotonic()-start,1),flush=True)
        if isinstance(best,list) and best and best[0][0]:
            _,_,d,opts,kept=best[0]
            for z in kept:
                sub=oneply(add(g,z),claims+((d,9),),parity,maxopts=5)
                print(" second reply",z,"best splits",sub,"sec",round(monotonic()-start,1),flush=True)
                if monotonic()-start>200: break
        if monotonic()-start>200: break
    if monotonic()-start>200: break
```
