```python
from itertools import combinations as cb, combinations_with_replacement as cr, product
from functools import reduce, lru_cache
from operator import or_
from collections import Counter
from time import monotonic
import numpy as np

def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b
def M(z): return sum(1<<j for j in z)
def U(z): return reduce(or_,z,0)
def adj(S): return tuple(M(j for j,t in enumerate(S) if not t&s) for s in S)

@lru_cache(None)
def cops(n,k):
    C=list(cr(range(n),k)); idx={c:i for i,c in enumerate(C)}
    cube=np.array([idx[tuple(sorted(c))] for c in product(range(n),repeat=k)]).reshape((n,)*k)
    return C,cube,tuple(np.array(z) for z in zip(*C))

def concrete(S):
    N=adj(S); n=len(S); R=1
    while (v:=R|U(N[i] for i in bits(R)))!=R:R=v
    counts=[0]*6
    def path(seq):
        counts[len(seq)-1]+=1
        if len(seq)==6:return
        for j in bits(N[seq[-1]]&~M(seq)):
            if not any(N[i]>>j&1 for i in seq[:-1]):path(seq+(j,))
    for i in range(n):path((i,))
    V=(1<<n)-1; B=[v|1<<i for i,v in enumerate(N)]; games={}
    for k in (1,2,3):
        C=list(cr(range(n),k)); idx={c:i for i,c in enumerate(C)}
        moves=[{idx[tuple(sorted(q))] for q in product(*(bits(B[i]) for i in c))} for c in C]
        F=[V&~U(B[i] for i in c) for c in C]; h=[]
        while True:
            h.append((sum(x.bit_count() for x in F),sum(bool(x) for x in F)))
            ex=[U(B[j] for j in bits(v)) for v in F]
            G=F.copy()
            for a,L in enumerate(moves):
                for b in L:G[a]&=ex[b]
            if G==F:break
            F=G
        games[k]=h
        if not all(F):break
    print("concrete",S,"connected vertices",R.bit_count(),"oriented paths",counts,
          "unrestricted (states,nonempty)",games,flush=True)
    return R.bit_count()==n and not counts[-1] and len(games)==3 and all(F)

@lru_cache(120)
def patterns(N,cap):
    H=[set() for _ in range(6)];H[0].add((0,0,0))
    def path(i,v,p,h,d):
        assert d<6
        H[d].add((v,h,v|p|N[i]))
        for j in bits(N[i]&~(v|p)):path(j,v|1<<j,p|N[i],h,d+1)
    for i in range(len(N)):path(i,1<<i,0,1<<i,1)
    one={(A|B,x|y) for a in range(3) for A,x,h in H[a] for B,y,_ in H[5-a] if not h&B}
    two={(A|B,x,y) for a in range(3) for A,x,h in H[a] for B,y,_ in H[4-a] if not h&B}
    for size,store in ((cap,one),(cap-1,two)):
        for c in cb(range(len(N)),size):
            if all(N[i]>>j&1 for i,j in cb(c,2)):
                v=M(c); store.add((v,v) if size==cap else (v,v,v))
    return one,two

class Game:
    def __init__(self,S,old,dom,cap):
        self.S=S; self.u=U(S); L=list(bits(self.u)); N=adj(S); n=len(S)
        one,two=patterns(N,cap)
        def pat(T):
            near=[M(j for j,t in enumerate(T) if not t&s) for s in S]; cache={}
            def f(A,x):
                if (A,x) not in cache:
                    w=(1<<len(T))-1
                    for i in bits(A):w&=near[i] if x>>i&1 else ~near[i]
                    cache[A,x]=w
                return cache[A,x]
            return f
        raw=[t for k in range(4) for c in cb(L,k) if (t:=M(c))&old in dom]
        f=pat(raw); bad=U(f(A,x) for A,x in one)
        self.T=T=[t for j,t in enumerate(raw) if not bad>>j&1]
        self.seed=M(T.index(s) for s in S); self.all=allT=(1<<len(T))-1
        contain={i:M(j for j,t in enumerate(T) if t>>i&1) for i in L}
        move=[allT&~U(contain[i] for i in bits(t)) for t in T]
        f=pat(T); forbid={}
        for A,x,y in two:
            p,q=f(A,x),f(A,y)
            if p and q:forbid[p]=forbid.get(p,0)|q;forbid[q]=forbid.get(q,0)|p
        for p,q in forbid.items():
            for j in bits(p):move[j]&=~q
        self.move=[v|1<<j for j,v in enumerate(move)]
        C,self.cube,self.tri=cops(n,3)
        safe=[M(j for j,t in enumerate(T) if t!=s and t&s) for s in S]
        self.base=[safe[i]&safe[j]&safe[k] for i,j,k in C]
        nb=[list(bits(v|1<<i)) for i,v in enumerate(N)]
        self.order=np.array(sum(nb,[]));self.off=np.cumsum([0]+[len(q) for q in nb[:-1]])
        self.cache={0:0}

    def expand(self,v):
        if v not in self.cache:self.cache[v]=U(self.move[j] for j in bits(v))
        return self.cache[v]

    def solve(self,D):
        while True:
            old=D
            for j in bits(self.seed):
                reach=1<<j
                for _ in range(4):
                    w=self.expand(reach)&D
                    if w==reach or w==D:reach=w;break
                    reach=w
                D&=reach
                if self.seed&~D:return None
            if old==D:break
        F=[v&D for v in self.base]
        while all(F):
            X=np.array([self.expand(v) for v in F],dtype=object)[self.cube]
            for a in range(3):X=np.bitwise_and.reduceat(X.take(self.order,axis=a),self.off,axis=a)
            G=[v&w for v,w in zip(F,X[self.tri].tolist())]
            if G==F:return D,F
            F=G
        return None

def classify(S,P,cap,seconds):
    P=frozenset(P); root=U(S); start=monotonic()
    # Full root traces in this SAT model name actual vertices. Partial
    # traces require at least one representative but allow arbitrarily many.
    A=S+tuple(sorted(t for t in P-set(S) if t.bit_count()==3))
    assert set(S)<=P
    stack=[(A,root,P)]; stat=Counter(); maxlabels=0; maxtriples=0
    while stack and monotonic()-start<seconds:
        A,old,dom=stack.pop()
        maxlabels=max(maxlabels,U(A).bit_count());maxtriples=max(maxtriples,len(A))
        g=Game(A,old,dom,cap); ans=g.solve(g.all)
        if ans is None:stat["game/diameter prune"]+=1;continue
        D,F=ans
        missing=P-{s&root for s in A}
        if missing:
            b=min((M(j for j in bits(D) if g.T[j]&root==t) for t in sorted(missing)),
                  key=lambda v:(v.bit_count(),v))
            if not b:stat["required trace impossible"]+=1; continue
            stat["required trace split"]+=1
        else:
            if g.solve(g.seed) is not None:
                assert concrete(A)
                print("COUNTEREXAMPLE",A,flush=True);return
            b=min((v for v in F if not v&g.seed),key=int.bit_count,default=D&~g.seed)
            def shrink(z):
                nonlocal b
                if not z:return
                v=M(z)
                if g.solve(D&~(b^v)) is None:b^=v
                elif len(z)>1:
                    k=len(z)//2;shrink(z[:k]);shrink(z[k:])
            shrink(list(bits(b)))
            assert b and not b&g.seed and g.solve(D&~b) is None
            stat["game split after all traces anchored"]+=1
        children=[]
        for j in sorted(bits(b),key=lambda j:(-g.T[j].bit_count(),g.T[j])):
            t=g.T[j]; z=g.u.bit_length()
            r=t|M(range(z,z+3-t.bit_count()))
            children.append((A+(r,),g.u,frozenset(g.T[i] for i in bits(D))))
            D^=1<<j
        stack.extend(children[::-1])
    print("root",S,"cap",cap,"root trace set",sorted(P),"result","OPEN" if stack else "EXCLUDED",
          "events",dict(stat),"max labels/triples",(maxlabels,maxtriples),"pending",len(stack),
          "seconds",round(monotonic()-start,2),flush=True)

for A in [(1153,146,1092,392,336,2192,1552,224,2240,2432,3200,1792,14336),
          (1153,146,1092,1048,592,3088,224,3136,896,3200,1792,14336)]:
    concrete(A)

S0=(13,98,28,97,14,112);S14=(69,168,322,524,112,896);S15=(145,1090,644,1048,224,1792)
for S,cap,q in [
    (S14,2,[136,520,96,640,292,196,328,608]),
    (S15,2,[1024,129,80,528,576,1152]),
    (S0,2,[8,32,3,17,18,36]),
    (S14,3,[64,512,260,516,640,518,146,162,196,328,176,704]),
    (S15,3,[513,1025,130,1028,136,544,1056,1152]),
    (S0,3,[4,32,3,17,18,36]),
    ((7,56,448),3,[32,17,129,20,96,320,21,265,81,97,50,88,304])
]:
    classify(S,set(S)|set(q),cap,32)
```
