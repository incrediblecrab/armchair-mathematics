```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import reduce, lru_cache
from operator import or_
from collections import Counter
from time import monotonic
import numpy as np

def I(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b
def M(z): return sum(1<<j for j in z)
def U(z): return reduce(or_,z,0)

def petersens():
    E=list(cb(range(5),2))
    D=[(i,j) for i,j in cb(range(10),2) if set(E[i])&set(E[j])]
    inc=[M(j for j,e in enumerate(D) if i in e) for i in range(10)]
    col=[M(c) for k in (4,3,2) for c in cb(range(10),k) if all(e in D for e in cb(c,2))]
    sup=[tuple(I(c)) for c in col]
    cv=[M(j for j,(a,b) in enumerate(D) if v>>a&1 and v>>b&1) for v in col]
    opts=[[i for i,v in enumerate(cv) if v>>j&1] for j in range(len(D))]
    perms=[]
    for p in permutations(range(5)):
        row=[E.index(tuple(sorted((p[i],p[j])))) for i,j in E]
        perms.append([1<<(2*col.index(M(row[i] for i in c))) for c in sup])
    seen=set(); result=[]
    def extras(lo,r,ok,z,code):
        if code not in seen:
            cnt=Counter(z); seen.update(sum(q[i]*v for i,v in cnt.items()) for q in perms)
            K=[col[i] for i in z]+[1<<i for i,a in enumerate(r) for _ in range(a)]
            result.append(tuple(M(a for a,c in enumerate(K) if c>>i&1) for i in range(10)))
        for i in range(lo,len(col)):
            if ok>>i&1 and all(r[a] for a in sup[i]):
                R=r.copy()
                for a in sup[i]:R[a]-=1
                extras(i,R,ok,z+[i],code+(1<<(2*i)))
    def cover(m,r,ok,z,code):
        if not m: extras(0,r,ok,z,code); return
        if any(not t and h&m for t,h in zip(r,inc)): return
        poss={i for i in I(ok) if cv[i]&m and all(r[a] and (r[a]>1 or not inc[a]&m&~cv[i]) for a in sup[i])}
        for i in min(([i for i in opts[j] if i in poss] for j in I(m)),key=len):
            R=r.copy()
            for a in sup[i]:R[a]-=1
            cover(m&~cv[i],R,ok,z+[i],code+(1<<(2*i))); ok^=1<<i
    cover((1<<len(D))-1,[3]*10,(1<<len(col))-1,[],0)
    return sorted(result,key=lambda s:(U(s).bit_count(),s))

@lru_cache(None)
def cops(n):
    C=list(cr(range(n),3)); idx={c:i for i,c in enumerate(C)}
    cube=np.array([idx[tuple(sorted(c))] for c in product(range(n),repeat=3)]).reshape(n,n,n)
    return C,cube,tuple(np.array(z) for z in zip(*C))

@lru_cache(120)
def patterns(N):
    H=[set() for _ in range(6)]; H[0].add((0,0,0))
    def walk(i,v,p,h,d):
        assert d<6
        H[d].add((v,h,v|p|N[i]))
        for j in I(N[i]&~(v|p)): walk(j,v|1<<j,p|N[i],h,d+1)
    for i in range(len(N)):walk(i,1<<i,0,1<<i,1)
    single={(A|B,x|y) for a in range(3) for A,x,h in H[a] for B,y,_ in H[5-a] if not h&B}
    pair={(A|B,x,y) for a in range(3) for A,x,h in H[a] for B,y,_ in H[4-a] if not h&B}
    for i in range(len(N)):
        for j in I(N[i]):
            if j<=i:continue
            v=1<<i|1<<j; pair.add((v,v,v))
            for k in I(N[i]&N[j]):
                if k>j: single.add((v|1<<k,v|1<<k))
    return single,pair

def haspath(N):
    def dfs(i,v,p,d):
        nxt=N[i]&~(p|v)
        if d==5:return bool(nxt)
        return any(dfs(j,v|1<<j,p|N[i],d+1) for j in I(nxt))
    return any(dfs(i,1<<i,0,1) for i in range(len(N)))

class Game:
    def __init__(self,S,old=0,domain=None):
        self.S=S; n=len(S); self.u=U(S); L=list(I(self.u))
        N=self.N=tuple(M(j for j,t in enumerate(S) if not t&s) for s in S)
        one,two=patterns(N)
        def pat(T):
            near=[M(j for j,t in enumerate(T) if not t&s) for s in S]
            full=(1<<len(T))-1; cache={}
            def f(A,x):
                if (A,x) not in cache:
                    w=full
                    for i in I(A): w&=near[i] if x>>i&1 else ~near[i]
                    cache[A,x]=w
                return cache[A,x]
            return f
        raw=[M(c) for k in range(4) for c in cb(L,k)]
        if domain is not None:raw=[t for t in raw if t&old in domain]
        f=pat(raw); bad=U(f(A,x) for A,x in one)
        T=self.T=[t for j,t in enumerate(raw) if not bad>>j&1]
        allT=self.all=(1<<len(T))-1; self.seed=M(T.index(s) for s in S)
        contain={i:M(j for j,t in enumerate(T) if t>>i&1) for i in L}
        meet=[U(contain[i] for i in I(t)) for t in T]
        move=[allT&~v for v in meet]
        part=M(j for j,t in enumerate(T) if t.bit_count()<3)
        self.non=[v|(part if t.bit_count()<3 else 0) for t,v in zip(T,meet)]
        f=pat(T); forbid={}
        for A,x,y in two:
            p,q=f(A,x),f(A,y)
            if p and q: forbid[p]=forbid.get(p,0)|q; forbid[q]=forbid.get(q,0)|p
        for p,q in forbid.items():
            for j in I(p):move[j]&=~q
        self.edge=move; self.move=[v|1<<j for j,v in enumerate(move)]
        self.sig=[M(j for j,s in enumerate(S) if not t&s) for t in T]
        self.hcache={}
        C,self.cube,self.tri=cops(n)
        safe=[M(j for j,t in enumerate(T) if t!=s and t&s) for s in S]
        self.base=[safe[i]&safe[j]&safe[k] for i,j,k in C]
        self.R={safe[i]&safe[j] for i in range(n) for j in I(N[i]) if j>i}
        nb=[list(I(v|1<<i)) for i,v in enumerate(N)]
        self.order=np.array(sum(nb,[])); self.offset=np.cumsum([0]+[len(q) for q in nb[:-1]])
        self.cache={0:0}

    def expands(self,v):
        if v not in self.cache:self.cache[v]=U(self.move[j] for j in I(v))
        return self.cache[v]

    def solve(self,D):
        while True:
            old=D
            for j in I(self.seed):
                reach=1<<j
                for _ in range(4):
                    w=self.expands(reach)&D
                    if w==reach or w==D:reach=w; break
                    reach=w
                D&=reach
                if self.seed&~D:return None
            if old==D:break
        F=[v&D for v in self.base]
        while all(F):
            X=np.array([self.expands(v) for v in F],dtype=object)[self.cube]
            for a in range(3):X=np.bitwise_and.reduceat(X.take(self.order,axis=a),self.offset,axis=a)
            G=[v&w for v,w in zip(F,X[self.tri].tolist())]
            if G==F:return D,F
            F=G
        return None

    def validrim(self,seq):
        T=[self.T[i] for i in seq]; k=len(T); eq=list(range(k))
        for a,b in cb(range(k),2):
            if (b-a not in (1,k-1)) and not T[a]&T[b]:
                if T[a].bit_count()!=2 or T[b].bit_count()!=2:return False
                x,y=eq[a],eq[b]; eq=[x if z==y else z for z in eq]
        for a,b in cb(range(k),2):
            if eq[a]==eq[b] and ((b-a in (1,k-1)) or T[a]==T[b]):return False
            if T[a]==T[b] and T[a].bit_count()==3:return False
        sig=tuple(self.sig[j] for j in seq)
        if sig not in self.hcache:
            N=list(self.N); n=len(N)
            for i,s in enumerate(sig):
                N.append(s|(1<<(n+(i+1)%k))|(1<<(n+(i-1)%k)))
                for a in I(s):N[a]|=1<<(n+i)
            self.hcache[sig]=not haspath(N)
        return self.hcache[sig]

    def hole(self,R):
        def extend(seq,order,chords):
            last=seq[-1]
            cand=R&self.edge[last]&order&chords
            if len(seq)>=3:
                for z in I(cand&self.edge[seq[0]]):
                    q=seq+(z,)
                    if self.validrim(q):return M(set(q))
            if len(seq)==5:return 0
            if len(seq)>=2:cand&=self.non[seq[0]]
            nc=chords if len(seq)==1 else chords&self.non[last]
            for z in I(cand):
                v=extend(seq+(z,),order,nc)
                if v:return v
            return 0
        for j in I(R):
            h=extend((j,),~((1<<j)-1),self.all)
            if h:return h
        return 0

def minimize(b,loses):
    def rec(z):
        nonlocal b
        if not z:return
        v=M(z)
        if loses(b^v):b^=v
        elif len(z)>1:
            k=len(z)//2;rec(z[:k]);rec(z[k:])
    rec(list(I(b)));return b

def branch(g):
    ans=g.solve(g.all)
    if ans is None:return "game/diameter",[]
    D,F=ans
    opt=[]
    for R in sorted({v&D for v in g.R},key=int.bit_count):
        if g.hole(R&g.seed):continue
        h=g.hole(R)
        if not h:return "residual",[]
        opt.append((R,h))
    starts=[v for v in F if not v&g.seed]
    b=min(starts,key=int.bit_count) if starts else D&~g.seed
    if not starts and g.solve(g.seed) is not None:raise AssertionError(("verify",g.S))
    b=minimize(b,lambda v:g.solve(D&~v) is None)
    for R,h in opt:
        cut=0
        while h and cut.bit_count()<b.bit_count():
            assert h&~g.seed
            cut|=h&~g.seed; h=g.hole(R&~cut)
        if not h and cut.bit_count()<=b.bit_count():
            b=minimize(cut,lambda v:not g.hole(R&~v))
        if b.bit_count()==1:break
    kids=[]
    for j in sorted(I(b),key=lambda j:(-g.T[j].bit_count(),g.T[j])):
        t=g.T[j]; k=g.u.bit_length()
        v=t|M(range(k,k+3-t.bit_count()))
        kids.append((g.S+(v,),g.u,frozenset(g.T[z] for z in I(D))))
        D^=1<<j
    return "split",kids

rr=petersens(); start=monotonic(); active={}; hist=Counter(); ids={}
for i,S in enumerate(rr):
    why,kids=branch(Game(S)); hist[why]+=1; ids[i]=why
    if kids:active[i]=kids[::-1]
print("Petersen root pass",dict(hist),"live (id,children)",[(i,len(q)) for i,q in active.items()],flush=True)
closed=[]; work=Counter(); deepest=10; labels=0
for budget in (1.0,3.0,9.0,30.0,90.0):
    for i in sorted(list(active),key=lambda i:(len(active[i]),i)):
        stop=min(start+245,monotonic()+budget); stack=active[i]
        while stack and monotonic()<stop:
            S,u,dom=stack.pop(); deepest=max(deepest,len(S)); labels=max(labels,U(S).bit_count())
            why,kids=branch(Game(S,u,dom)); work[why]+=1;stack.extend(kids[::-1])
        if not stack:closed.append(i);del active[i]
        if monotonic()>start+245:break
    if not active or monotonic()>start+245:break
print("closed by branching",sorted(closed),"child events",dict(work),"deepest",deepest,
      "max labels",labels,"still open (id,pending)",[(i,len(q)) for i,q in active.items()],
      "total excluded",len(rr)-len(active),"seconds",round(monotonic()-start,2),flush=True)
```
