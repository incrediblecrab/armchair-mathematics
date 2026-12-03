```python
from itertools import combinations as comb, combinations_with_replacement as cwr
from functools import reduce
from operator import or_
from collections import Counter
import numpy as np
from time import monotonic

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def M(xs): return sum(1<<x for x in xs)
def union(xs): return reduce(or_,xs,0)

def key(S):
    cols={}
    for i,s in enumerate(S):
        for a in bits(s): cols[a]=cols.get(a,0)|(1<<i)
    return tuple(sorted(cols.values()))

def unkey(k,n): return tuple(M(a for a,c in enumerate(k) if c>>i&1) for i in range(n))

def roots(m):
    states=[(7,56)]
    for i in range(m):
        seen={}
        for S in states:
            u=union(S).bit_length()
            for a,b,c in comb(range(u+1),3):
                t=(1<<a)|(1<<b)|(1<<c)
                if not t&S[0] or not t&S[1] or t in S: continue
                if any((not(t&s))!=(j==i-1 or (i==m-1 and j==0)) for j,s in enumerate(S[2:])): continue
                R=S[2:]+(t,)
                if i+1<m: k=key(S+(t,))
                else:
                    k=min(key(e+tuple(R[(z+d*j)%m] for j in range(m)))
                          for e in (S[:2],S[:2][::-1]) for z in range(m) for d in (-1,1))
                if k not in seen: seen[k]=unkey(k,len(S)+1)
        states=list(seen.values())
    return sorted(states,key=lambda S:(union(S).bit_count(),S))

class Game:
    def __init__(self,S):
        S=self.S=tuple(S); n=len(S); U=self.U=union(S)
        adj=[M(j for j,t in enumerate(S) if not s&t) for s in S]
        seg=[set() for _ in range(6)]; seg[0].add((0,0,0))
        def walk(i,v,p,h,d):
            if d==6: raise ValueError("P6 seed")
            seg[d].add((v,h,v|p|adj[i]))
            for j in bits(adj[i]&~(v|p)): walk(j,v|1<<j,p|adj[i],h,d+1)
        for i in range(n): walk(i,1<<i,0,1<<i,1)
        def pattern(T):
            near=[M(j for j,t in enumerate(T) if not t&s) for s in S]
            cache={}
            def f(A,x):
                if (A,x) not in cache:
                    v=(1<<len(T))-1
                    for i in bits(A): v&=near[i] if x>>i&1 else ~near[i]
                    cache[A,x]=v
                return cache[A,x]
            return f
        L=list(bits(U)); raw=[M(c) for k in range(4) for c in comb(L,k)]
        f=pattern(raw); bad=0
        for a in range(3):
            for A,x,H in seg[a]:
                for B,y,_ in seg[5-a]:
                    if not H&B: bad|=f(A|B,x|y)
        T=self.T=[t for j,t in enumerate(raw) if not bad>>j&1]
        self.all=allT=(1<<len(T))-1
        self.seed=M(T.index(s) for s in S)
        contain={i:M(j for j,t in enumerate(T) if t>>i&1) for i in L}
        move=[allT&~union(contain[i] for i in bits(t)) for t in T]
        f=pattern(T); forbid={}
        for a in range(3):
            for A,x,H in seg[a]:
                for B,y,_ in seg[4-a]:
                    if H&B: continue
                    p,q=f(A|B,x),f(A|B,y)
                    if p and q:
                        forbid[p]=forbid.get(p,0)|q; forbid[q]=forbid.get(q,0)|p
        for p,q in forbid.items():
            for j in bits(p): move[j]&=~q
        self.move=[v|1<<j for j,v in enumerate(move)]
        safe=[M(j for j,t in enumerate(T) if t!=s and t&s) for s in S]
        self.C=C=list(cwr(range(n),3))
        self.base=[safe[i]&safe[j]&safe[k] for i,j,k in C]
        ci={c:j for j,c in enumerate(C)}
        self.cube=np.array([ci[tuple(sorted((i,j,k)))] for i in range(n) for j in range(n) for k in range(n)]).reshape(n,n,n)
        self.tri=tuple(np.array(z) for z in zip(*C))
        self.N=[list(bits(v|1<<i)) for i,v in enumerate(adj)]
    def solve(self,allow=None,early=False):
        if allow is None: allow=self.all
        F=[v&allow for v in self.base]; rounds=0
        while not early or all(F):
            cache={0:0}
            def expand(v):
                if v not in cache: cache[v]=union(self.move[j] for j in bits(v))
                return cache[v]
            X=np.array([expand(v) for v in F],dtype=object)[self.cube]
            for a in range(3):
                Y=np.moveaxis(X,a,0)
                X=np.moveaxis(np.stack([np.bitwise_and.reduce(Y[nb],axis=0) for nb in self.N]),0,a)
            G=[v&w for v,w in zip(F,X[self.tri].tolist())]
            if G==F: break
            F=G; rounds+=1
        return F,rounds

def show(S): return [tuple(bits(s)) for s in S]

for m in (4,5,6):
    start=monotonic(); rr=roots(m)
    stats=Counter(); splits=Counter(); examples=[]
    for i,S in enumerate(rr):
        g=Game(S); F,r=g.solve(); u=g.U.bit_count()
        if not all(F):
            stats[u,"excluded"]+=1
            continue
        bl=sorted(set(v for v in F if not v&g.seed),key=lambda v:(v.bit_count(),v))
        if not bl:
            stats[u,"no pure fiber"]+=1
            continue
        b=bl[0]; stats[u,"branch"]+=1; splits[b.bit_count()]+=1
        assert not all(g.solve(g.all^b,True)[0])
        examples.append((b.bit_count(),i,show(S),[tuple(bits(g.T[j])) for j in bits(b)]))
    print("C",m,"roots",len(rr),"status",sorted(stats.items()),"split sizes",sorted(splits.items()),
          "easiest split",min(examples) if examples else None,
          "seconds",round(monotonic()-start,2),flush=True)
```
