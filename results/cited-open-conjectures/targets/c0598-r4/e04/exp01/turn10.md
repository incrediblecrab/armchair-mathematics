```python
from itertools import combinations, combinations_with_replacement, product
from functools import reduce, lru_cache
from operator import or_, and_
from collections import Counter
import random, time

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def add(A,m):
    return tuple(a|((m>>i&1)<<len(A)) for i,a in enumerate(A))+(m,)

def p6(A):
    def go(v,u,f,d):
        nxt=A[v]&~(u|f)
        if d==5:return bool(nxt)
        return any(go(w,u|1<<w,f|A[v],d+1) for w in bits(nxt))
    return any(go(v,1<<v,0,1) for v in range(len(A)))

def cores(h):
    full=(1<<h)-1
    base=add(add(tuple(1<<((i-1)%h)|1<<((i+1)%h) for i in range(h)),0),1<<h)
    perms=[tuple(sum(1<<((d+s*i)%h) for i in bits(m)) for m in range(full+1))
           for d in range(h) for s in (-1,1)]
    for x,y in combinations(range(1,full),2):
        if x|y!=full or min(tuple(sorted((p[x],p[y]))) for p in perms)!=(x,y):continue
        swap=any(p[x]==y and p[y]==x for p in perms)
        for t,e,f in product((0,1),repeat=3):
            if swap and e>f:continue
            for z in ((1,) if t else (0,1)):
                A=add(add(base,x|((2|e)<<h)),y|((1<<(1-t)|f<<t|z<<2)<<h))
                if not p6(A):yield (x,y,t,e,f,z),A

@lru_cache(None)
def cols(n):
    T=(1<<(1<<n))-1
    return tuple((T//((1<<(1<<i))+1))<<(1<<i) for i in range(n))

def board(A,B):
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
    ok=full&~cube(B,0)
    for t,i,j in arms(5):ok &= ~cube(t,i|j)
    ms=tuple(bits(ok))
    contacts=[sum(1<<(n+i) for i,m in enumerate(ms) if m>>v&1) for v in range(n)]
    ext=((1<<len(ms))-1)<<n
    @lru_cache(None)
    def face(t,h):
        if not t:return ext
        b=t&-t
        return face(t^b,h&~b)&(contacts[b.bit_length()-1] if b&h else ~contacts[b.bit_length()-1])
    adj=[a|1<<v|contacts[v] for v,a in enumerate(A)]+[ext|m for m in ms]
    for t,i,j in arms(4):
        u,v=face(t,i),face(t,j)
        if v:
            for k in bits(u):adj[k]&=~v
    cube.cache_clear()
    face.cache_clear()
    return ms,adj

@lru_cache(None)
def layouts(n):
    C=tuple(combinations_with_replacement(range(n),3))
    L={c:i for i,c in enumerate(C)}
    T=tuple((x,y,z) for x in range(n) for y,z in combinations_with_replacement(range(n),2))
    S=tuple((x,y,z) for x,y in combinations_with_replacement(range(n),2) for z in range(n))
    return C,L,T,{c:i for i,c in enumerate(T)},S,{c:i for i,c in enumerate(S)}

class Game:
    def __init__(self,A,B):
        n=len(A)
        self.C,self.L,T,TL,S,SL=layouts(n)
        self.ms,self.adj=board(A,B)
        self.full=(1<<len(self.adj))-1
        self.W=[self.full&~(self.adj[x]|self.adj[y]|self.adj[z]) for x,y,z in self.C]
        D=[list(bits(a|1<<v)) for v,a in enumerate(A)]
        self.layers=(
            [tuple(self.L[tuple(sorted((i,y,z)))] for i in D[x]) for x,y,z in T],
            [tuple(TL[x,min(i,z),max(i,z)] for i in D[y]) for x,y,z in S],
            [tuple(SL[x,y,i] for i in D[z]) for x,y,z in self.C])
    def settle(self):
        for d in range(100):
            W=self.W
            if not any(W):return
            def back(w):
                a=0
                for r in bits(w):
                    a|=self.adj[r]
                    if a==self.full:break
                return a
            b={w:back(w) for w in set(W)}
            Q=[b[w] for w in W]
            for layer in self.layers:
                Q=[reduce(and_,map(Q.__getitem__,indices)) for indices in layer]
            V=[w&q for w,q in zip(W,Q)]
            if V==W:return
            self.W=V
        raise AssertionError("iteration limit")

def test(A,h):
    n=len(A);B=15<<h
    P=Game(A,B)
    P.settle()
    if not all(P.W):return "base exclusion",0,0,0
    idx={m:n+i for i,m in enumerate(P.ms)}
    vac=[P.L[tuple(i for i in bits(B) if i!=v)] for v in bits(B)]
    oldmask=(1<<n)-1
    children=[]
    needed=reduce(or_,(P.W[j] for j in vac),0)&~oldmask
    rawstarts=needed.bit_count()
    for r in bits(needed):
        m=P.ms[r-n]
        assert (m&B).bit_count()==1
        j=vac[(m&B).bit_length()-1-h]
        G=Game(add(A,m),B)
        ci=[G.L[c] for c in P.C]
        mp=list(range(n))+[r]+[idx[x&oldmask] for x in G.ms]
        groups=[0]*len(P.adj)
        for i,k in enumerate(mp):groups[k]|=1<<i
        # An exterior mask in a named child projects according to the low
        # n bits. The new named vertex itself projects to its old type r.
        children.append((j,r,G,ci,groups,mp))
    for epoch in range(1,31):
        old=P.W[:]
        feasible={j:[0]*len(old) for j in vac}
        for j in vac:
            if old[j]&oldmask:
                feasible[j]=old[:]  # a named hole vertex can witness this vacancy
        for j,r,G,ci,groups,mp in children:
            if not (old[j]>>r&1):continue
            lift={}
            for k,w in zip(ci,old):
                if w not in lift:lift[w]=reduce(or_,(groups[i] for i in bits(w)),0)
                G.W[k]&=lift[w]
            G.settle()
            # Naming this robber is legal at ANY placement where it has mask r.
            childbit=1<<n
            for k,i in enumerate(ci):
                if not G.W[i]&childbit:P.W[k]&=~(1<<r)
            if not G.W[ci[j]]&childbit:continue
            # A counterexample must realize SOME losing private start for
            # EACH vacancy. Every other losing state in that same graph must
            # project from the board naming the chosen witness.
            proj={}
            F=feasible[j]
            for k,i in enumerate(ci):
                w=G.W[i]
                if w not in proj:proj[w]=reduce(or_,(1<<mp[v] for v in bits(w)),0)
                F[k]|=proj[w]
        for F in feasible.values():P.W=[w&f for w,f in zip(P.W,F)]
        P.settle()
        if not all(P.W):return "joint exclusion",epoch,rawstarts,0
        if P.W==old:
            return "survives",epoch,rawstarts,min(w.bit_count() for w in P.W)
    raise AssertionError("outer iteration limit")

for h,budget in ((4,60),(5,72),(6,100)):
    rows=list(cores(h))
    random.Random(906+h).shuffle(rows)
    start=time.monotonic()
    hist=Counter()
    examples={}
    for i,(key,A) in enumerate(rows):
        status,epoch,nroots,left=test(A,h)
        hist[status]+=1
        if status not in examples or epoch>examples[status][1]:
            examples[status]=(key,epoch,nroots,left)
        if time.monotonic()-start>budget:break
    print("C",h,"entire dominating biclique of size four; joint vacancy-witness test:",
          dict(hist),"finished",i+1,"of",len(rows),
          "examples (core, refinement epochs, initially named root types, min survivors)",
          examples,"seconds",round(time.monotonic()-start,1),flush=True)
```
