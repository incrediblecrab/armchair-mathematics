```python
from itertools import combinations as cb, combinations_with_replacement as cr
from collections import Counter
from functools import reduce, lru_cache
from operator import or_
from time import monotonic
import numpy as np

def I(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b
def M(z): return sum(1<<i for i in z)
def U(z): return reduce(or_,z,0)

@lru_cache(maxsize=40000)
def canon(S):
    K=tuple(sorted(M(i for i,s in enumerate(S) if s>>a&1) for a in I(U(S))))
    triples=[tuple(a for a,c in enumerate(K) if c>>i&1) for i in range(len(S))]
    inc=[list(I(c)) for c in K]
    def rec(color):
        while True:
            row=[tuple(sorted(color[a] for a in t)) for t in triples]
            sig=[(color[a],tuple(sorted(row[i] for i in inc[a]))) for a in range(len(K))]
            ix={x:i for i,x in enumerate(sorted(set(sig)))}
            new=[ix[x] for x in sig]
            if new==color: break
            color=new
        G=[[i for i,x in enumerate(color) if x==j] for j in range(len(ix))]
        ties=[g for g in G if len({K[i] for i in g})>1]
        if not ties:
            order=sum(G,[])
            return tuple(sorted(M(i for i,a in enumerate(order) if a in t) for t in triples))
        g=min(ties,key=len); vals=[]
        for c in sorted({K[i] for i in g}):
            new=color.copy(); new[next(i for i in g if K[i]==c)]=len(ix)
            vals.append(rec(new))
        return min(vals)
    return rec([0]*len(K))

class Game:
    def __init__(self,S,climit):
        n=len(S); L=list(I(U(S)))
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
        def isclique(c):
            return all(not S[i]&S[j] for i,j in cb(c,2))
        raw=[M(c) for k in range(4) for c in cb(L,k)]
        f=pat(raw); bad=0
        for c in cb(range(n),climit):
            if isclique(c): bad|=f(M(c),M(c))
        for a in range(3):
            for A,x,h in H[a]:
                for B,y,_ in H[5-a]:
                    if not h&B: bad|=f(A|B,x|y)
        T=self.T=[t for j,t in enumerate(raw) if not bad>>j&1]
        self.all=allT=(1<<len(T))-1; self.seed=M(T.index(s) for s in S)
        contain={i:M(j for j,t in enumerate(T) if t>>i&1) for i in L}
        move=[allT&~U(contain[i] for i in I(t)) for t in T]
        f=pat(T); forbid={}
        for c in cb(range(n),climit-1):
            if isclique(c):
                p=f(M(c),M(c))
                forbid[p]=forbid.get(p,0)|p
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
        self.cube=np.array([ci[tuple(sorted((i,j,k)))] for i in range(n) for j in range(n) for k in range(n)]).reshape(n,n,n)
        self.tri=tuple(zip(*C))
        nb=[list(I(v|1<<i)) for i,v in enumerate(N)]
        self.order=np.array(sum(nb,[])); self.offset=np.cumsum([0]+[len(q) for q in nb[:-1]])
    def solve(self,allow):
        cache={0:0}
        def expand(v):
            if v not in cache: cache[v]=U(self.move[j] for j in I(v))
            return cache[v]
        # All actual seed-to-vertex distances are <=4. Distances in this
        # optimistic trace graph can only be smaller. Apply to a fixed point.
        while True:
            old=allow
            for j in I(self.seed):
                reach=1<<j
                for _ in range(4):
                    nxt=expand(reach)&allow
                    if nxt==reach or nxt==allow:
                        reach=nxt; break
                    reach=nxt
                allow &= reach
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

def search(initial,limit,budget):
    start=monotonic(); todo=[canon(initial)]; seen=set(); deg=Counter(); sizes=Counter(); pr=Counter(); largest=0
    while todo and monotonic()-start<budget:
        S=todo.pop()
        if S in seen: continue
        seen.add(S); sizes[len(S)]+=1; largest=max(largest,U(S).bit_count())
        g=Game(S,limit); F=g.solve(g.all)
        if F is None: pr[len(S)]+=1; continue
        b=g.cut(F)
        if b is None:
            print("CONCRETE: independently verify",S,flush=True)
            return
        branches=set()
        for j in I(b):
            t=g.T[j]; u=U(S).bit_length()
            v=t|M(range(u,u+3-t.bit_count()))
            branches.add(canon(tuple(sorted(S+(v,)))))
        deg[b.bit_count(),len(branches)]+=1
        todo.extend(sorted(branches,reverse=True))
        if len(seen)<8: print("node",len(seen),"triples",len(S),"cut",b.bit_count(),"unique",len(branches),flush=True)
    print("clique limit",limit,"nodes",len(seen),"prunes",sum(pr.values()),"by order",sorted(sizes.items()),
          "max labels",largest,"cut sizes / distinct children",deg.most_common(15),
          "open",len(set(todo)-seen),"seconds",round(monotonic()-start,2),flush=True)
    if todo: print("next open seed",next((s for s in reversed(todo) if s not in seen),None),flush=True)

# Turn 5 disposed of completions with four disjoint triples. Test the
# complementary case with a triangle, including disconnected partial seeds.
search((7,56,448),3,245)
```
