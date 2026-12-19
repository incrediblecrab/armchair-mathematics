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

@lru_cache(None)
def cops(n):
    C=list(cr(range(n),3)); idx={c:i for i,c in enumerate(C)}
    cube=np.array([idx[tuple(sorted(c))] for c in product(range(n),repeat=3)]).reshape(n,n,n)
    return C,cube,tuple(np.array(z) for z in zip(*C))

def paths(N):
    H=[set() for _ in range(6)]; H[0].add((0,0,0))
    def dfs(i,v,p,h,d):
        if d==6: raise ValueError("P6")
        H[d].add((v,h,v|p|N[i]))
        for j in I(N[i]&~(v|p)): dfs(j,v|1<<j,p|N[i],h,d+1)
    for i in range(len(N)): dfs(i,1<<i,0,1<<i,1)
    return H

class Game:
    def __init__(self,S,oldU=0,allowed=None):
        self.S=S; self.u=U(S); L=list(I(self.u)); n=len(S)
        N=self.N=[M(j for j,t in enumerate(S) if not t&s) for s in S]
        H=paths(N)
        def pat(T):
            near=[M(j for j,t in enumerate(T) if not t&s) for s in S]; cache={}
            def f(A,x):
                if (A,x) not in cache:
                    v=(1<<len(T))-1
                    for i in I(A): v&=near[i] if x>>i&1 else ~near[i]
                    cache[A,x]=v
                return cache[A,x]
            return f
        self.edges=edges=[(i,j) for i in range(n) for j in I(N[i]) if j>i]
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
        self.ad=move
        self.move=[v|1<<j for j,v in enumerate(move)]
        self.partial=M(j for j,t in enumerate(T) if t.bit_count()<3)
        self.nonedge=[allT&~(allT&~U(contain[i] for i in I(t))) |
                      (self.partial if t.bit_count()<3 else 0) for t in T]
        self.sig=[M(i for i,s in enumerate(S) if not t&s) for t in T]
        self.okcache={}
        C,self.cube,self.tri=cops(n)
        self.safe=[M(j for j,t in enumerate(T) if t!=s and t&s) for s in S]
        self.base=[self.safe[i]&self.safe[j]&self.safe[k] for i,j,k in C]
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

    def compatible_hole(self,seq):
        # Outside an edge every residual triple needs >=2 seed labels.
        # Distinct missing labels suffice except where a nonedge forces equality.
        T=[self.T[j] for j in seq]; k=len(T); eq=list(range(k))
        def edge(a,b): return (b-a)%k in (1,k-1)
        for a,b in cb(range(k),2):
            if not edge(a,b) and not T[a]&T[b]:
                if T[a].bit_count()==3 or T[b].bit_count()==3: return False
                x,y=eq[a],eq[b]; eq=[x if z==y else z for z in eq]
        for a,b in cb(range(k),2):
            if eq[a]==eq[b] and (edge(a,b) or T[a]==T[b]): return False
            if T[a]==T[b] and T[a].bit_count()==3: return False
        sig=tuple(self.sig[j] for j in seq)
        if sig not in self.okcache:
            N=self.N.copy(); n=len(N)
            for a,v in enumerate(sig):
                N.append(v|(1<<(n+(a+1)%k))|(1<<(n+(a-1)%k)))
                for b in I(v): N[b]|=1<<(n+a)
            # If a rim vertex already belongs to S, this test duplicates it as
            # a false twin. Neither P6 nor K4 can contain a false-twin pair.
            try: paths(N)
            except ValueError: ok=False
            else:
                ok=True
                for a in range(k):
                    common=sig[a]&sig[(a+1)%k]
                    if any(self.N[i]&common for i in I(common)): ok=False; break
            self.okcache[sig]=ok
        return self.okcache[sig]

    def hole(self,R):
        # Enumerate projected cyclic walks, including repeated partial traces.
        # The smallest trace is a legal starting point even with repetitions.
        def extend(seq,opened,chords):
            last=seq[-1]
            if len(seq)>=3:
                ends=R&self.ad[last]&self.ad[seq[0]]&chords&opened
                for z in I(ends):
                    q=seq+(z,)
                    if self.compatible_hole(q): return M(set(q))
            if len(seq)==5: return 0
            cand=R&self.ad[last]&opened&chords
            if len(seq)>=2: cand&=self.nonedge[seq[0]]
            for z in I(cand):
                nc=chords if len(seq)==1 else chords&self.nonedge[last]
                h=extend(seq+(z,),opened,nc)
                if h: return h
            return 0
        for j in I(R):
            h=extend((j,),~((1<<j)-1),self.all)
            if h: return h
        return 0

def minimize(b,loses):
    def go(z):
        nonlocal b
        v=M(z)
        if loses(b^v): b^=v
        elif len(z)>1:
            h=len(z)//2; go(z[:h]); go(z[h:])
    go(list(I(b)))
    return b

def blockers(g,allow,F):
    # A second exact source of branch clauses for the same trace game:
    # while two cops guard an edge, a chordal residual loses to the third.
    pairs=sorted({g.safe[i]&g.safe[j]&allow for i,j in g.edges},key=int.bit_count)
    candidates=[]
    for R in pairs:
        if g.hole(R&g.seed): continue
        h=g.hole(R)
        if not h: return 0,"no possible residual hole"
        candidates.append(R)
    b0=min((v for v in F if not v&g.seed),key=int.bit_count,default=allow^g.seed)
    if not b0 or g.solve(allow^b0) is not None:
        raise AssertionError("independently verify seed "+str(g.S))
    b=minimize(b0,lambda removed:g.solve(allow^removed) is None)
    why="game cut"
    for R in candidates:
        if b.bit_count()==1: break
        cut=0
        while cut.bit_count()<2*b.bit_count():
            h=g.hole(R&~cut)
            if not h:
                cut=minimize(cut,lambda removed:not g.hole(R&~removed))
                if cut.bit_count()<b.bit_count(): b,why=cut,"hole cut"
                break
            assert h&~g.seed
            cut|=h&~g.seed
    return b,why

def search(initial,budget):
    start=monotonic(); stack=[(initial,0,None)]; hist=Counter(); dep=Counter(); mx=0
    while stack and monotonic()-start<budget:
        S,u,old=stack.pop(); g=Game(S,u,old); dep[len(S)]+=1; mx=max(mx,g.u.bit_count())
        ans=g.solve(g.all)
        if ans is None: hist["game/diameter prune"]+=1; continue
        allow,F=ans; b,why=blockers(g,allow,F); hist[why]+=1
        if not b: continue
        todo=[]
        for j in sorted(I(b),key=lambda j:(-g.T[j].bit_count(),g.T[j])):
            t=g.T[j]; k=g.u.bit_length()
            v=t|M(range(k,k+3-t.bit_count()))
            todo.append((S+(v,),g.u,frozenset(g.T[z] for z in I(allow))))
            allow^=1<<j
        stack.extend(todo[::-1])
    print("seed",initial,"counts",dict(hist),"nodes by triples",sorted(dep.items()),
          "max labels",mx,"open",len(stack),"seconds",round(monotonic()-start,2),flush=True)

# The easiest and all four >=11-label edge+C6 roots from turn 4.
for S in [(98,140,11,84,161,262,56,448),
          (592,1408,145,1090,644,1048,224,1792),
          (1153,336,146,1092,392,1552,224,1792),
          (1153,592,146,1092,896,1048,224,1792),
          (2305,1184,290,2180,1288,2096,448,3584)]:
    search(S,45)
```
