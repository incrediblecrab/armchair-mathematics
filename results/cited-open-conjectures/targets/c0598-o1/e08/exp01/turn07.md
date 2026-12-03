```python
from itertools import combinations as cb, combinations_with_replacement as cr, product
from collections import Counter
from functools import reduce
from operator import or_
from time import monotonic
import numpy as np

def I(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b
def M(z): return sum(1<<i for i in z)
def U(z): return reduce(or_,z,0)

def cycle_roots():
    # A label's incidence set on an induced C6 is independent. A label
    # covering an opposite pair cannot cover any third rim vertex.
    opp=[(i,i+3) for i in range(3)]
    def parity(V,cap):
        E=list(cb(V,2))
        for t in range(3):
            for mult in product(range(int(t==0),3),repeat=3):
                rem=[cap[v]-t-sum(z for e,z in zip(E,mult) if v in e) for v in V]
                if min(rem)<0: continue
                yield [M(V)]*t+[M(e) for e,z in zip(E,mult) for _ in range(z)]+[
                    1<<v for v,r in zip(V,rem) for _ in range(r)]
    perm=[{c:M((z+d*i)%6 for i in I(c)) for c in range(64)}
          for z in range(6) for d in (-1,1)]
    keys=set()
    for mult in product((1,2),repeat=3):
        cap=[3-mult[i%3] for i in range(6)]
        op=[M(e) for e,z in zip(opp,mult) for _ in range(z)]
        for a,b in product(parity((0,2,4),cap),parity((1,3,5),cap)):
            cols=op+a+b
            keys.add(min(tuple(sorted(p[c] for c in cols)) for p in perm))
    return [tuple(M(j for j,c in enumerate(K) if c>>i&1) for i in range(6))
            for K in sorted(keys,key=lambda k:(len(k),k))]

class Game:
    def __init__(self,S,limit=3):
        n=len(S); L=list(I(U(S))); self.S=S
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
        def cliques(k):
            return [M(c) for c in cb(range(n),k) if all(not S[i]&S[j] for i,j in cb(c,2))]
        raw=[M(c) for k in range(4) for c in cb(L,k)]
        f=pat(raw); bad=U(f(c,c) for c in cliques(limit))
        for a in range(3):
            for A,x,h in H[a]:
                for B,y,_ in H[5-a]:
                    if not h&B: bad|=f(A|B,x|y)
        T=self.T=[t for j,t in enumerate(raw) if not bad>>j&1]
        self.all=allT=(1<<len(T))-1; self.seed=M(T.index(s) for s in S)
        contain={i:M(j for j,t in enumerate(T) if t>>i&1) for i in L}
        move=[allT&~U(contain[i] for i in I(t)) for t in T]
        f=pat(T); forbid={}
        for c in cliques(limit-1):
            p=f(c,c); forbid[p]=forbid.get(p,0)|p
        for a in range(3):
            for A,x,h in H[a]:
                for B,y,_ in H[4-a]:
                    if h&B: continue
                    p,q=f(A|B,x),f(A|B,y)
                    if p and q: forbid[p]=forbid.get(p,0)|q; forbid[q]=forbid.get(q,0)|p
        for p,q in forbid.items():
            for j in I(p): move[j]&=~q
        self.move=[v|1<<j for j,v in enumerate(move)]
        safe=[M(j for j,t in enumerate(T) if t!=s and t&s) for s in S]
        C=list(cr(range(n),3)); self.base=[safe[i]&safe[j]&safe[k] for i,j,k in C]
        ci={c:j for j,c in enumerate(C)}
        self.cube=np.array([ci[tuple(sorted((i,j,k)))] for i,j,k in product(range(n),repeat=3)]).reshape(n,n,n)
        self.tri=tuple(zip(*C))
        nb=[list(I(v|1<<i)) for i,v in enumerate(N)]
        self.order=np.array(sum(nb,[])); self.offset=np.cumsum([0]+[len(q) for q in nb[:-1]])
    def solve(self,allow):
        cache={0:0}
        def expand(v):
            if v not in cache: cache[v]=U(self.move[j] for j in I(v))
            return cache[v]
        while True:
            old=allow
            for j in I(self.seed):
                reach=1<<j
                for _ in range(4):
                    nxt=expand(reach)&allow
                    if nxt==reach or nxt==allow:
                        reach=nxt; break
                    reach=nxt
                allow&=reach
                if self.seed&~allow: return None
            if old==allow: break
        F=[v&allow for v in self.base]
        while all(F):
            X=np.array([expand(v) for v in F],dtype=object)[self.cube]
            for a in range(3): X=np.bitwise_and.reduceat(X.take(self.order,axis=a),self.offset,axis=a)
            G=[v&w for v,w in zip(F,X[self.tri].tolist())]
            if G==F: return F
            F=G
        return None
    def cut(self,F):
        cands={v for v in F if not v&self.seed}
        if cands: b=min(cands,key=lambda v:(v.bit_count(),v))
        else:
            if self.solve(self.seed) is not None: return None
            b=self.all^self.seed
        def shrink(z):
            nonlocal b
            v=M(z)
            if self.solve(self.all^(b^v)) is None: b^=v
            elif len(z)>1:
                h=len(z)//2; shrink(z[:h]); shrink(z[h:])
        shrink(list(I(b)))
        assert b and not b&self.seed and self.solve(self.all^b) is None
        return b

rr=cycle_roots()
print("C6 label-incidence orbits:",len(rr),"by labels",sorted(Counter(U(s).bit_count() for s in rr).items()),flush=True)
for limit in (2,3):
    start=monotonic(); hist=Counter(); kids=Counter(); examples=[]
    for i,S in enumerate(rr):
        g=Game(S,limit); F=g.solve(g.all)
        if F is None:
            hist[U(S).bit_count(),0]+=1; continue
        b=g.cut(F); hist[U(S).bit_count(),b.bit_count()]+=1
        # First-realized branching: alternatives already tested are forbidden
        # by their entire trace on the parent alphabet, including fresh labels.
        oldU=U(S); prev=set(); survive=0
        for j in I(b):
            t=g.T[j]; v=t|M(range(oldU.bit_length(),oldU.bit_length()+3-t.bit_count()))
            h=Game(S+(v,),limit)
            allow=M(k for k,w in enumerate(h.T) if (w&oldU) not in prev)
            if h.solve(allow) is not None: survive+=1
            prev.add(t)
        kids[b.bit_count(),survive]+=1
        examples.append((survive,b.bit_count(),i,S))
    print("clique limit",limit,"root (labels,cut size), 0=excluded",sorted(hist.items()),
          "first-level (children,live)",sorted(kids.items()),"easiest surviving roots",
          sorted(e for e in examples if e[0])[:3],"seconds",round(monotonic()-start,2),flush=True)
```
