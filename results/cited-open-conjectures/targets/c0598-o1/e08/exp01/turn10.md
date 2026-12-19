```python
from itertools import combinations as cb, combinations_with_replacement as cr, product
from functools import reduce, lru_cache
from operator import or_
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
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

def rimroots():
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

class Game:
    def __init__(self,S,cap):
        self.S=S; L=list(I(U(S))); n=len(S)
        N=[M(j for j,t in enumerate(S) if not t&s) for s in S]
        H=[set() for _ in range(6)]; H[0].add((0,0,0))
        def dfs(i,v,p,h,d):
            if d==6: raise ValueError("P6 seed")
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
        f=pat(raw); bad=U(f(c,c) for c in cliques(cap))
        for a in range(3):
            for A,x,h in H[a]:
                for B,y,_ in H[5-a]:
                    if not h&B: bad|=f(A|B,x|y)
        T=self.T=[t for j,t in enumerate(raw) if not bad>>j&1]
        self.all=allT=(1<<len(T))-1; self.seed=M(T.index(s) for s in S)
        contain={i:M(j for j,t in enumerate(T) if t>>i&1) for i in L}
        move=[allT&~U(contain[i] for i in I(t)) for t in T]
        f=pat(T); forbid={}
        for c in cliques(cap-1):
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
        C,self.cube,self.tri=cops(n)
        safe=[M(j for j,t in enumerate(T) if t!=s and t&s) for s in S]
        self.base=[safe[i]&safe[j]&safe[k] for i,j,k in C]
        nb=[list(I(v|1<<i)) for i,v in enumerate(N)]
        self.order=np.array(sum(nb,[])); self.offset=np.cumsum([0]+[len(q) for q in nb[:-1]])
        self.cache={0:0}

    def expand(self,v):
        if v not in self.cache: self.cache[v]=U(self.move[j] for j in I(v))
        return self.cache[v]

    def loses(self,allow):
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
                if self.seed&~allow: return True
            if old==allow: break
        F=[v&allow for v in self.base]
        while all(F):
            X=np.array([self.expand(v) for v in F],dtype=object)[self.cube]
            for a in range(3): X=np.bitwise_and.reduceat(X.take(self.order,axis=a),self.offset,axis=a)
            G=[v&w for v,w in zip(F,X[self.tri].tolist())]
            if G==F: return False
            F=G
        return True

def experiment(S,cap,budget):
    start=monotonic(); g=Game(S,cap); T=g.T; n=len(T); allT=g.all
    # Boolean j+1 means that this trace occurs somewhere in ONE completion.
    # Root-level trace deletions and clauses never bound the outside alphabet.
    hist=Counter(); full=M(j for j,t in enumerate(T) if t.bit_count()==3)
    saf=[M(k for k,u in enumerate(T) if (t&u and (t!=u or not (full>>j&1))) or
           (not (full>>j&1) and not (full>>k&1))) for j,t in enumerate(T)]
    definite=[M(k for k,u in enumerate(T) if not t&u and (full>>j&1 or full>>k&1)) for j,t in enumerate(T)]
    non=[M(k for k,u in enumerate(T) if t&u) for t in T]
    def obstructions(P):
        found=set()
        def path(i,seq,nonlast):
            if len(found)>=50: return
            if len(seq)==6:
                found.add(M(seq)); return
            for j in I(P&definite[i]&nonlast&~M(seq)):
                path(j,seq+(j,),nonlast&non[i])
        def clique(v,Q,d):
            if len(found)>=50:return
            if d==cap+1: found.add(v); return
            while Q:
                b=Q&-Q; Q^=b; j=b.bit_length()-1
                clique(v|b,Q&definite[j],d+1)
        clique(0,P,0)
        for i in I(P): path(i,(i,),allT)
        return found
    @lru_cache(180)
    def refine(extra):
        if not extra: return g, list(1<<j for j in range(n))
        u=U(S); fresh=u.bit_length()
        E=tuple(T[j]|M(range(fresh,fresh+3-T[j].bit_count())) for j in extra)
        assert sum(t.bit_count()<3 for t in (T[j] for j in extra))<=1
        h=Game(S+E,cap)
        classes=[0]*n; idx={t:j for j,t in enumerate(T)}
        for j,t in enumerate(h.T):
            p=t&u
            if p in idx: classes[idx[p]]|=1<<j
        return h,classes
    def cut(P,extra):
        h,cl=refine(extra)
        A=U(cl[j] for j in I(P))
        if not h.loses(A): return None
        b=allT^P
        def rec(z):
            nonlocal A,b
            if not z:return
            ext=U(cl[j] for j in z)
            if h.loses(A|ext):
                A|=ext; b^=M(z)
            elif len(z)>1:
                k=len(z)//2; rec(z[:k]);rec(z[k:])
        rec(list(I(b)))
        return b

    result="time limit"; info=None
    with Solver(name='g4') as sat:
        for j in I(g.seed): sat.add_clause([j+1])
        while monotonic()-start<budget:
            if not sat.solve(): result="EXCLUDED"; break
            P=M(x-1 for x in sat.get_model() if 0<x<=n)
            hist["models"]+=1
            ob=obstructions(P)
            if ob:
                for v in ob: sat.add_clause([-i-1 for i in I(v&~g.seed)])
                hist["forced induced obstruction clauses"]+=len(ob)
                continue
            violations=0
            for a,b,c in cb(I(P),3):
                safe=saf[a]&saf[b]&saf[c]
                if not P&safe:
                    v=((1<<a)|(1<<b)|(1<<c))&~g.seed
                    sat.add_clause([-i-1 for i in I(v)]+[i+1 for i in I(safe)])
                    violations+=1
            if violations:
                hist["necessary safe start clauses"]+=violations; continue
            fs=list(I(P&full&~g.seed)); ps=list(I(P&~full))
            # Up to five optional full triples and one optional partial trace:
            # their realization as an enlarged seed is unique up to relabeling.
            extras=[()]+[(j,) for j in fs+ps]
            order=sorted(fs,key=lambda j:((saf[j]&P).bit_count(),j))
            prefix=tuple(sorted(order[:5]))
            if len(prefix)>=2: extras.append(prefix)
            if prefix: extras.extend(tuple(sorted(prefix+(j,))) for j in ps)
            for extra in extras:
                b=cut(P,extra)
                if b is not None:
                    sat.add_clause([-j-1 for j in extra]+[j+1 for j in I(b)])
                    hist["game/diameter clauses"]+=1
                    break
            else:
                result="abstract model"; info=(P.bit_count(),len(fs),len(ps),[T[j] for j in I(P)]);break
    print("seed",S,"cap",cap,result,dict(hist),"abstract witness",info,"seconds",round(monotonic()-start,2),flush=True)

rr=rimroots()
for cap in (2,3):
    for i in (11,14,15,0):
        experiment(rr[i],cap,24)
experiment((7,56,448),3,38)
```
