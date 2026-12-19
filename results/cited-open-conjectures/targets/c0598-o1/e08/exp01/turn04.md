```python
from itertools import combinations as cb, combinations_with_replacement as cr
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
def cols(S): return tuple(sorted(M(i for i,s in enumerate(S) if s>>a&1) for a in I(U(S))))
def rows(K,n): return tuple(M(a for a,c in enumerate(K) if c>>i&1) for i in range(n))
def roots(m):
    states=[(7,56)]
    for i in range(m):
        seen={}
        for S in states:
            for c in cb(range(U(S).bit_length()+1),3):
                t=M(c)
                if t in S or not(t&S[0] and t&S[1]): continue
                if any((not(t&s))!=(j==i-1 or (i==m-1 and j==0)) for j,s in enumerate(S[2:])): continue
                R=S[2:]+(t,)
                k=cols(S+(t,)) if i+1<m else min(cols(e+tuple(R[(z+d*j)%m] for j in range(m))) for e in (S[:2],S[:2][::-1]) for z in range(m) for d in (-1,1))
                if k not in seen: seen[k]=rows(k,len(S)+1)
        states=list(seen.values())
    return sorted(states,key=lambda S:(U(S).bit_count(),S))

def canon(S):
    K=cols(S)
    n=len(K)
    H=rows(K,len(S))
    incident=[[i for i in I(c)] for c in K]
    triples=[tuple(I(t)) for t in H]
    def rec(color):
        while True:
            row=[tuple(sorted(color[a] for a in t)) for t in triples]
            sig=[(color[a],tuple(sorted(row[i] for i in incident[a]))) for a in range(n)]
            ix={x:i for i,x in enumerate(sorted(set(sig)))}
            new=[ix[x] for x in sig]
            if new==color: break
            color=new
        groups=[[i for i,z in enumerate(color) if z==j] for j in range(len(ix))]
        tied=[g for g in groups if len(set(K[i] for i in g))>1]
        if not tied:
            order=[a for g in groups for a in g]
            return tuple(sorted(M(i for i,a in enumerate(order) if a in t) for t in triples))
        g=min(tied,key=len); vals=[]
        for c in sorted(set(K[i] for i in g)):
            new=color.copy(); new[next(i for i in g if K[i]==c)]=len(ix)
            vals.append(rec(new))
        return min(vals)
    return rec([0]*n)

class Game:
    def __init__(self,S):
        self.S=S; n=len(S); L=list(I(U(S)))
        N=[M(j for j,t in enumerate(S) if not t&s) for s in S]
        seg=[set() for _ in range(6)]; seg[0].add((0,0,0))
        def dfs(i,v,p,h,d):
            if d==6: raise ValueError("P6 seed")
            seg[d].add((v,h,v|p|N[i]))
            for j in I(N[i]&~(v|p)): dfs(j,v|1<<j,p|N[i],h,d+1)
        for i in range(n): dfs(i,1<<i,0,1<<i,1)
        def pattern(T):
            near=[M(j for j,t in enumerate(T) if not t&s) for s in S]; cache={}
            def f(A,x):
                if (A,x) not in cache:
                    v=(1<<len(T))-1
                    for i in I(A): v&=near[i] if x>>i&1 else ~near[i]
                    cache[A,x]=v
                return cache[A,x]
            return f
        raw=[M(c) for k in range(4) for c in cb(L,k)]
        f=pattern(raw); bad=0
        for a in range(3):
            for A,x,H in seg[a]:
                for B,y,_ in seg[5-a]:
                    if not H&B: bad|=f(A|B,x|y)
        T=self.T=[t for j,t in enumerate(raw) if not bad>>j&1]
        allT=self.all=(1<<len(T))-1; self.seed=M(T.index(s) for s in S)
        contain={i:M(j for j,t in enumerate(T) if t>>i&1) for i in L}
        move=[allT&~U(contain[i] for i in I(t)) for t in T]
        f=pattern(T); forbid={}
        for a in range(3):
            for A,x,H in seg[a]:
                for B,y,_ in seg[4-a]:
                    if H&B: continue
                    p,q=f(A|B,x),f(A|B,y)
                    if p and q: forbid[p]=forbid.get(p,0)|q; forbid[q]=forbid.get(q,0)|p
        for p,q in forbid.items():
            for j in I(p): move[j]&=~q
        self.move=[v|1<<j for j,v in enumerate(move)]
        safe=[M(j for j,t in enumerate(T) if t!=s and t&s) for s in S]
        self.C=C=list(cr(range(n),3)); self.base=[safe[i]&safe[j]&safe[k] for i,j,k in C]
        ci={c:j for j,c in enumerate(C)}
        self.cube=np.array([ci[tuple(sorted((i,j,k)))] for i in range(n) for j in range(n) for k in range(n)]).reshape(n,n,n)
        self.tri=tuple(zip(*C))
        nb=[list(I(v|1<<i)) for i,v in enumerate(N)]
        self.order=np.array(sum(nb,[])); self.offset=np.cumsum([0]+[len(q) for q in nb[:-1]])
    def solve(self,allow,early=True):
        F=[v&allow for v in self.base]
        while not early or all(F):
            cache={0:0}
            def expand(v):
                if v not in cache: cache[v]=U(self.move[j] for j in I(v))
                return cache[v]
            X=np.array([expand(v) for v in F],dtype=object)[self.cube]
            for a in range(3): X=np.bitwise_and.reduceat(X.take(self.order,axis=a),self.offset,axis=a)
            G=[v&w for v,w in zip(F,X[self.tri].tolist())]
            if G==F: break
            F=G
        return F
    def cut(self,F):
        cands=sorted(set(v for v in F if not v&self.seed),key=lambda v:(v.bit_count(),v))
        b=cands[0] if cands else self.all^self.seed
        if not cands and all(self.solve(self.seed)): return None
        def shrink(z):
            nonlocal b
            v=M(z)
            if not all(self.solve(self.all^(b^v))): b^=v
            elif len(z)>1:
                h=len(z)//2; shrink(z[:h]); shrink(z[h:])
        shrink(list(I(b)))
        return b

def search(initial,budget,limit):
    start=monotonic(); pending=[canon(initial)]; seen=set(); stats=Counter(); deg=Counter()
    while pending and monotonic()-start<budget and len(seen)<limit:
        S=pending.pop()
        if S in seen: continue
        seen.add(S); g=Game(S); F=g.solve(g.all); stats['nodes']+=1
        stats['max labels']=max(stats['max labels'],U(S).bit_count())
        stats['max triples']=max(stats['max triples'],len(S))
        if not all(F): stats['prunes']+=1; continue
        b=g.cut(F)
        if b is None:
            stats['concrete survivors']+=1
            if stats['concrete survivors']<=2: print('verify seed!',S,flush=True)
            continue
        assert b and not b&g.seed
        children=set()
        for j in I(b):
            t=g.T[j]; u=U(S).bit_length()
            v=t|M(range(u,u+3-t.bit_count()))
            children.add(canon(S+(v,)))
        deg[b.bit_count(),len(children)]+=1
        pending.extend(sorted(children,reverse=True))
    return dict(stats),sorted(deg.items()),len(set(pending)-seen),round(monotonic()-start,2)

rr=roots(6)
ids=[34]+[i for i,S in enumerate(rr) if U(S).bit_count()>=11]
print('C6 selected:',ids,flush=True)
for i in ids:
    print('root',i,'seed',rr[i], 'results',search(rr[i],47,5000),flush=True)
```
