```python
from itertools import combinations as cb, combinations_with_replacement as cr, product
from functools import reduce, lru_cache
from operator import or_
from collections import Counter
from time import monotonic
import numpy as np

def I(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b
def M(z): return sum(1<<i for i in z)
def U(z): return reduce(or_,z,0)

def roots():
    def parity(V,cap):
        E=list(cb(V,2))
        for t in range(3):
            for nz in product(range(int(not t),3),repeat=3):
                rem=[cap[v]-t-sum(z for e,z in zip(E,nz) if v in e) for v in V]
                if min(rem)>=0:
                    yield [M(V)]*t+[M(e) for e,z in zip(E,nz) for _ in range(z)]+[1<<v for v,r in zip(V,rem) for _ in range(r)]
    perm=[{c:M((z+d*i)%6 for i in I(c)) for c in range(64)} for z in range(6) for d in (-1,1)]
    keys=set()
    for nz in product((1,2),repeat=3):
        cap=[3-nz[i%3] for i in range(6)]
        op=[M((i,i+3)) for i,z in enumerate(nz) for _ in range(z)]
        for a,b in product(parity((0,2,4),cap),parity((1,3,5),cap)):
            keys.add(min(tuple(sorted(p[c] for c in op+a+b)) for p in perm))
    return [tuple(M(j for j,c in enumerate(K) if c>>i&1) for i in range(6)) for K in sorted(keys,key=lambda k:(len(k),k))]

@lru_cache(None)
def cops(n):
    C=list(cr(range(n),3)); ci={c:j for j,c in enumerate(C)}
    cube=np.array([ci[tuple(sorted(q))] for q in product(range(n),repeat=3)]).reshape(n,n,n)
    return C,cube,tuple(np.array(z) for z in zip(*C))

class Game:
    def __init__(self,S,oldU=0,allowed=None):
        self.S=S; self.u=U(S); L=list(I(self.u)); n=len(S)
        N=[M(j for j,t in enumerate(S) if not t&s) for s in S]
        H=[set() for _ in range(6)]; H[0].add((0,0,0))
        def dfs(i,v,p,h,d):
            assert d<6
            H[d].add((v,h,v|p|N[i]))
            for j in I(N[i]&~(v|p)): dfs(j,v|1<<j,p|N[i],h,d+1)
        for i in range(n): dfs(i,1<<i,0,1<<i,1)
        def pat(T):
            near=[M(j for j,t in enumerate(T) if not t&s) for s in S]; cache={}
            def f(A,x):
                if (A,x) not in cache:
                    v=(1<<len(T))-1
                    for i in I(A): v&=near[i] if x>>i&1 else ~near[i]
                    cache[A,x]=v
                return cache[A,x]
            return f
        edges=[(i,j) for i in range(n) for j in I(N[i]) if j>i]
        raw=[M(c) for k in range(4) for c in cb(L,k)]
        if allowed is not None: raw=[t for t in raw if (t&oldU) in allowed]
        f=pat(raw); bad=0
        for i,j in edges:
            for k in I(N[i]&N[j]):
                if k>j:
                    v=(1<<i)|(1<<j)|(1<<k); bad|=f(v,v)
        for a in range(3):
            for A,x,h in H[a]:
                for B,y,_ in H[5-a]:
                    if not h&B: bad|=f(A|B,x|y)
        T=self.T=[t for j,t in enumerate(raw) if not bad>>j&1]
        self.all=allT=(1<<len(T))-1; self.seed=M(T.index(s) for s in S)
        contain={i:M(j for j,t in enumerate(T) if t>>i&1) for i in L}
        move=[allT&~U(contain[i] for i in I(t)) for t in T]
        f=pat(T); forbid={}
        for i,j in edges:
            v=(1<<i)|(1<<j); p=f(v,v); forbid[p]=forbid.get(p,0)|p
        for a in range(3):
            for A,x,h in H[a]:
                for B,y,_ in H[4-a]:
                    if h&B: continue
                    p,q=f(A|B,x),f(A|B,y)
                    if p and q: forbid[p]=forbid.get(p,0)|q; forbid[q]=forbid.get(q,0)|p
        for p,q in forbid.items():
            for j in I(p): move[j]&=~q
        self.move=[v|1<<j for j,v in enumerate(move)]
        C,self.cube,self.tri=cops(n)
        safe=[M(j for j,t in enumerate(T) if t!=s and t&s) for s in S]
        self.base=[safe[i]&safe[j]&safe[k] for i,j,k in C]
        nb=[list(I(v|1<<i)) for i,v in enumerate(N)]
        self.order=np.array(sum(nb,[])); self.offset=np.cumsum([0]+[len(q) for q in nb[:-1]])
        self.cache={0:0}

    def expand(self,v):
        if v not in self.cache: self.cache[v]=U(self.move[j] for j in I(v))
        return self.cache[v]

    def solve(self,allow):
        while True:
            old=allow
            for j in I(self.seed):
                reach=1<<j
                for _ in range(4):
                    nxt=self.expand(reach)&allow
                    if nxt==reach or nxt==allow:
                        reach=nxt; break
                    reach=nxt
                allow&=reach
                if self.seed&~allow: return None
            if old==allow: break
        F=[v&allow for v in self.base]
        while all(F):
            X=np.array([self.expand(v) for v in F],dtype=object)[self.cube]
            for a in range(3): X=np.bitwise_and.reduceat(X.take(self.order,axis=a),self.offset,axis=a)
            G=[v&w for v,w in zip(F,X[self.tri].tolist())]
            if G==F: return allow,F
            F=G
        return None

    def cut(self,allow,F):
        cands={v for v in F if not v&self.seed}
        if cands: b=min(cands,key=lambda v:(v.bit_count(),v))
        else:
            if self.solve(self.seed) is not None: return None
            b=allow^self.seed
        def shrink(z):
            nonlocal b
            v=M(z)
            if self.solve(allow^(b^v)) is None: b^=v
            elif len(z)>1:
                h=len(z)//2; shrink(z[:h]); shrink(z[h:])
        shrink(list(I(b)))
        assert b and not b&self.seed and self.solve(allow^b) is None
        return b

def concrete(S):
    n=len(S); N=[{j for j,t in enumerate(S) if not s&t}|{i} for i,s in enumerate(S)]
    comp={0}
    while (new:=set.union(*(N[j] for j in comp)))!=comp: comp=new
    counts=[0]*6
    def path(seq):
        counts[len(seq)-1]+=1
        if len(seq)==6:return
        for j in N[seq[-1]]-set(seq):
            if all(j not in N[i] for i in seq[:-1]):path(seq+(j,))
    for i in range(n):path((i,))
    C=list(cr(range(n),3))
    moves={c:{tuple(sorted(d)) for d in product(*(N[i] for i in c))} for c in C}
    F={c:set(range(n))-set.union(*(N[i] for i in c)) for c in C}; hist=[]
    while True:
        hist.append((sum(map(len,F.values())),sum(map(bool,F.values()))))
        G={c:{r for r in F[c] if all(N[r]&F[d] for d in moves[c])} for c in C}
        if G==F: break
        F=G
    print("INDEPENDENT CERTIFICATE",S,len(comp),counts,hist,flush=True)
    assert len(comp)==n and counts[-1]==0 and all(F.values())

def search(S):
    stack=[(S,0,None)]
    stat=Counter()
    while stack:
        S,oldU,allowed=stack.pop()
        g=Game(S,oldU,allowed); ans=g.solve(g.all); stat['nodes']+=1
        stat['labels']=max(stat['labels'],g.u.bit_count()); stat['triples']=max(stat['triples'],len(S))
        if ans is None: stat['prunes']+=1
        else:
            allow,F=ans; b=g.cut(allow,F)
            if b is None:
                concrete(S)
                return
            # First-realized trace partitions the completions, not just the seeds.
            kids=[]
            for j in sorted(I(b),key=lambda j:(-g.T[j].bit_count(),g.T[j])):
                t=g.T[j]; u=g.u.bit_length()
                v=t|M(range(u,u+3-t.bit_count()))
                kids.append((S+(v,),g.u,frozenset(g.T[k] for k in I(allow))))
                allow^=1<<j
            stack.extend(kids[::-1])
        yield stat,len(stack)

rr=roots()
order=[11,14,10,15]+[i for i in range(len(rr)) if i not in (11,14,10,15)]
jobs={i:search(rr[i]) for i in order}
last={}; done=set(); end=monotonic()+250
for budget in (6,12,30,120):
    for i in order:
        if i in done or monotonic()>=end: continue
        stop=min(end,monotonic()+budget)
        for stat,left in jobs[i]:
            last[i]=(dict(stat),left)
            if not left:
                done.add(i); print("CLOSED C6 root",i,last[i],flush=True); break
            if monotonic()>=stop: break
    if len(done)==len(rr) or monotonic()>=end: break
print("cap 3; closed",sorted(done),"unfinished (root,stats,pending)",[(i,*last[i]) for i in order if i in last and i not in done],flush=True)
```
