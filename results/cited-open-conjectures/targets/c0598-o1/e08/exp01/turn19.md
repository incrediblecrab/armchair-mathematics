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
def adj(S): return tuple(M(j for j,t in enumerate(S) if not t&s) for s in S)

E=[M(c) for c in cb(range(5),2)]
forbidden=adj(E[:-1])
# Remove the endpoints of an edge from Petersen: delete {0,1} and {3,4}.
target=adj([t for t in E if t not in (3,24)])

def autos(N):
    return [p for p in permutations(range(len(N)))
            if all(N[i].bit_count()==N[p[i]].bit_count() for i in range(len(N)))
            and all(bool(N[i]>>j&1)==bool(N[p[i]]>>p[j]&1) for i,j in cb(range(len(N)),2))]

def representations(N):
    n=len(N); D=[(a,b) for a,b in cb(range(n),2) if not N[a]>>b&1]
    inc=[M(j for j,e in enumerate(D) if i in e) for i in range(n)]
    col=[c for k in range(n,1,-1) for c in cb(range(n),k) if all(e in D for e in cb(c,2))]
    cv=[M(j for j,(a,b) in enumerate(D) if a in c and b in c) for c in col]
    opts=[[i for i,v in enumerate(cv) if v>>j&1] for j in range(len(D))]
    perms=[[1<<(2*col.index(tuple(sorted(p[i] for i in c)))) for c in col] for p in autos(N)]
    seen=set(); result=[]; leaves=0
    def extras(lo,r,ok,z,code):
        nonlocal leaves
        leaves+=1
        if code not in seen:
            cnt=Counter(z);orb={sum(q[i]*v for i,v in cnt.items()) for q in perms}
            assert not seen&orb
            seen.update(orb)
            K=[M(col[i]) for i in z]+[1<<i for i,a in enumerate(r) for _ in range(a)]
            S=tuple(M(a for a,c in enumerate(K) if c>>i&1) for i in range(n))
            assert len(set(S))==n and adj(S)==N
            result.append(S)
        for i in range(lo,len(col)):
            if ok>>i&1 and all(r[a] for a in col[i]):
                R=r.copy()
                for a in col[i]:R[a]-=1
                extras(i,R,ok,z+[i],code+(1<<(2*i)))
    def cover(m,r,ok,z,code):
        if not m:extras(0,r,ok,z,code);return
        if any(not t and h&m for t,h in zip(r,inc)):return
        poss={i for i in I(ok) if cv[i]&m and all(r[a] and (r[a]>1 or not inc[a]&m&~cv[i]) for a in col[i])}
        for i in min(([i for i in opts[j] if i in poss] for j in I(m)),key=len):
            R=r.copy()
            for a in col[i]:R[a]-=1
            cover(m&~cv[i],R,ok,z+[i],code+(1<<(2*i)));ok^=1<<i
    cover((1<<len(D))-1,[3]*n,(1<<len(col))-1,[],0)
    assert leaves==len(seen)
    return sorted(result,key=lambda s:(U(s).bit_count(),s)),leaves,len(perms)

def templates(P):
    aut=autos(P); ans=[]
    for d in (1,2):
        orbits=set()
        for c in cb(range(len(P)),d):
            if d==2 and not P[c[0]]>>c[1]&1:continue
            orbits.add(min(tuple(sorted(p[i] for i in c)) for p in aut))
        for c in sorted(orbits):
            pool=set(range(len(P)))-set(c); used=[]
            while pool:
                a=max(pool,key=lambda i:((P[i]&M(used)).bit_count(),(P[i]&M(pool)).bit_count(),-i))
                used.append(a);pool.remove(a)
            links=[tuple(bool(P[a]>>b&1) for b in used[:i]) for i,a in enumerate(used)]
            outs=[tuple(i for i,a in enumerate(used) if P[m]>>a&1) for m in c]
            ans.append((links,outs))
    return ans
templ=templates(forbidden)

@lru_cache(120)
def patterns(N):
    H=[set() for _ in range(6)];H[0].add((0,0,0))
    def path(i,v,p,h,d):
        assert d<6
        H[d].add((v,h,v|p|N[i]))
        for j in I(N[i]&~(v|p)):path(j,v|1<<j,p|N[i],h,d+1)
    for i in range(len(N)):path(i,1<<i,0,1<<i,1)
    one={(A|B,x|y) for a in range(3) for A,x,h in H[a] for B,y,_ in H[5-a] if not h&B}
    two={(A|B,x,y) for a in range(3) for A,x,h in H[a] for B,y,_ in H[4-a] if not h&B}
    for i,ni in enumerate(N):
        for j in I(ni):
            if j<=i:continue
            v=1<<i|1<<j;two.add((v,v,v))
            for k in I(ni&N[j]):
                if k>j:one.add((v|1<<k,v|1<<k))
    V=(1<<len(N))-1
    for links,outs in templ:
        dest=one if len(outs)==1 else two
        def visit(seq,A):
            k=len(seq)
            if k==len(links):
                dest.add((A,)+tuple(M(seq[i] for i in q) for q in outs));return
            w=V^A
            for a,b in zip(seq,links[k]):w&=N[a] if b else ~N[a]
            for j in I(w):visit(seq+(j,),A|1<<j)
        visit((),0)
    return one,two

@lru_cache(None)
def cops(n):
    C=list(cr(range(n),3)); idx={c:i for i,c in enumerate(C)}
    cube=np.array([idx[tuple(sorted(c))] for c in product(range(n),repeat=3)]).reshape(n,n,n)
    return C,cube,tuple(np.array(z) for z in zip(*C))

class Game:
    def __init__(self,S,old=0,dom=None):
        self.S=S;n=len(S);self.u=U(S);L=list(I(self.u)); N=self.N=adj(S)
        one,two=patterns(N)
        def pat(T):
            near=[M(j for j,t in enumerate(T) if not t&s) for s in S];cache={}
            def f(A,x):
                if (A,x) not in cache:
                    w=(1<<len(T))-1
                    for i in I(A):
                        w&=near[i] if x>>i&1 else ~near[i]
                        if not w:break
                    cache[A,x]=w
                return cache[A,x]
            return f
        raw=[M(c) for k in range(4) for c in cb(L,k)]
        if dom is not None:raw=[t for t in raw if t&old in dom]
        f=pat(raw);bad=U(f(A,x) for A,x in one)
        self.T=T=[t for j,t in enumerate(raw) if not bad>>j&1]
        self.seed=M(T.index(s) for s in S);self.all=allT=(1<<len(T))-1
        contain={i:M(j for j,t in enumerate(T) if t>>i&1) for i in L}
        meet=[U(contain[i] for i in I(t)) for t in T]
        move=[allT&~v for v in meet];part=M(j for j,t in enumerate(T) if t.bit_count()<3)
        f=pat(T);forbid={}
        for A,x,y in two:
            p=f(A,x)
            if not p:continue
            q=f(A,y)
            if q:forbid[p]=forbid.get(p,0)|q;forbid[q]=forbid.get(q,0)|p
        for p,q in forbid.items():
            for j in I(p):move[j]&=~q
        self.edge=move;self.move=[v|1<<j for j,v in enumerate(move)]
        self.non=[v|(part if t.bit_count()<3 else 0) for t,v in zip(T,meet)]
        self.sig=[M(j for j,s in enumerate(S) if not s&t) for t in T];self.hcache={}
        C,self.cube,self.tri=cops(n)
        safe=[M(j for j,t in enumerate(T) if t!=s and t&s) for s in S]
        self.base=[safe[i]&safe[j]&safe[k] for i,j,k in C]
        self.R={safe[i]&safe[j] for i in range(n) for j in I(N[i]) if j>i}
        nb=[list(I(v|1<<i)) for i,v in enumerate(N)]
        self.order=np.array(sum(nb,[]));self.off=np.cumsum([0]+[len(q) for q in nb[:-1]])
        self.cache={0:0}

    def expand(self,v):
        if v not in self.cache:self.cache[v]=U(self.move[j] for j in I(v))
        return self.cache[v]

    def solve(self,D):
        while True:
            old=D
            for j in I(self.seed):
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

    def validrim(self,seq):
        T=[self.T[i] for i in seq]; k=len(T); eq=list(range(k))
        for a,b in cb(range(k),2):
            if b-a not in (1,k-1) and not T[a]&T[b]:
                if T[a].bit_count()!=2 or T[b].bit_count()!=2:return False
                x,y=eq[a],eq[b];eq=[x if z==y else z for z in eq]
        for a,b in cb(range(k),2):
            if eq[a]==eq[b] and (b-a in (1,k-1) or T[a]==T[b]):return False
            if T[a]==T[b] and T[a].bit_count()==3:return False
        sig=tuple(self.sig[j] for j in seq)
        if sig not in self.hcache:
            N=list(self.N);n=len(N)
            for i,s in enumerate(sig):
                N.append(s|(1<<(n+(i+1)%k))|(1<<(n+(i-1)%k)))
                for a in I(s):N[a]|=1<<(n+i)
            def dfs(i,v,p,d):
                nxt=N[i]&~(p|v)
                if d==5:return bool(nxt)
                return any(dfs(j,v|1<<j,p|N[i],d+1) for j in I(nxt))
            self.hcache[sig]=not any(dfs(i,1<<i,0,1) for i in range(len(N)))
        return self.hcache[sig]

    def hole(self,R):
        def extend(seq,order,chords):
            last=seq[-1];cand=R&self.edge[last]&order&chords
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

def branch(S,old=0,dom=None):
    g=Game(S,old,dom);ans=g.solve(g.all)
    if ans is None:return "game/diameter",[]
    D,F=ans;opt=[]
    for R in sorted({v&D for v in g.R},key=int.bit_count):
        if g.hole(R&g.seed):continue
        h=g.hole(R)
        if not h:return "residual",[]
        opt.append((R,h))
    starts=[v for v in F if not v&g.seed]
    b=min(starts,key=int.bit_count) if starts else D&~g.seed
    if not starts and g.solve(g.seed) is not None:
        return "verify",[]
    # A cheap residual blocker can save expensive rounds of game minimization.
    for R,h in opt:
        cut=0
        while h and cut.bit_count()<min(12,b.bit_count()):
            assert h&~g.seed
            cut|=h&~g.seed;h=g.hole(R&~cut)
        if not h and cut.bit_count()<=b.bit_count():
            c=minimize(cut,lambda v:not g.hole(R&~v))
            if c.bit_count()<b.bit_count():b=c
        if b.bit_count()==1:break
    if b.bit_count()>1:
        if g.solve(D&~b) is None:b=minimize(b,lambda v:g.solve(D&~v) is None)
    kids=[]
    for j in sorted(I(b),key=lambda j:(-g.T[j].bit_count(),g.T[j])):
        t=g.T[j];k=g.u.bit_length()
        v=t|M(range(k,k+3-t.bit_count()))
        kids.append((S+(v,),g.u,frozenset(g.T[z] for z in I(D))))
        D^=1<<j
    assert kids
    return "split",kids

def verify(S):
    N=adj(S);n=len(S);B=[v|1<<i for i,v in enumerate(N)];reach=1
    while (w:=U(B[j] for j in I(reach)))!=reach:reach=w
    paths=[0]*6
    def rec(q):
        paths[len(q)-1]+=1
        if len(q)==6:return
        for j in I(N[q[-1]]&~M(q)):
            if all(not N[i]>>j&1 for i in q[:-1]):rec(q+(j,))
    for i in range(n):rec((i,))
    C=list(cr(range(n),3));ix={c:j for j,c in enumerate(C)}
    moves=[{ix[tuple(sorted(q))] for q in product(*(I(B[i]) for i in c))} for c in C]
    F=[((1<<n)-1)&~U(B[i] for i in c) for c in C];hist=[]
    while True:
        hist.append((sum(x.bit_count() for x in F),sum(bool(x) for x in F)))
        ex=[U(B[j] for j in I(v)) for v in F]
        G=F.copy()
        for i,nb in enumerate(moves):
            for j in nb:G[i]&=ex[j]
        if G==F:break
        F=G
    print("INDEPENDENT unrestricted verification",S,"connected order",reach.bit_count(),"oriented paths",paths,"three-cop rounds",hist,flush=True)
    assert reach.bit_count()==n and paths[5]==0 and all(F)

start=monotonic();rr,fixed,na=representations(target)
print("8-vertex seed: automorphisms",na,"fixed-row representations",fixed,"orbits",len(rr),
      "by labels",sorted(Counter(U(s).bit_count() for s in rr).items()),flush=True)
active={}; closed=set(); hist=Counter(); work=Counter(); candidates=[]
for i,S in enumerate(rr):
    why,kids=branch(S);hist[why]+=1
    if kids:active[i]=kids[::-1]
    elif why=="verify":verify(S);candidates.append(S)
    else:closed.add(i)
print("root results",dict(hist),"first-cut sizes",sorted(Counter(len(q) for q in active.values()).items()),
      "seconds",round(monotonic()-start,2),flush=True)
deep=8;labels=0
for share in (.25,1,3,10,40,120):
    for i in sorted(list(active),key=lambda i:(len(active[i]),-U(rr[i]).bit_count(),i)):
        stop=min(start+245,monotonic()+share);stack=active[i]
        while stack and monotonic()<stop:
            S,u,dom=stack.pop();deep=max(deep,len(S));labels=max(labels,U(S).bit_count())
            why,kids=branch(S,u,dom);work[why]+=1;stack.extend(kids[::-1])
            if why=="verify":verify(S);candidates.append(S);break
        if not stack:
            if not candidates:closed.add(i)
            del active[i]
        if monotonic()>start+245 or candidates:break
    if not active or monotonic()>start+245 or candidates:break
print("closed",len(closed),"by labels",sorted(Counter(U(rr[i]).bit_count() for i in closed).items()),
      "child events",dict(work),"deepest triples/max labels",deep,labels,
      "open",len(active),"pending",sum(map(len,active.values())),"candidates",candidates,
      "seconds",round(monotonic()-start,2),flush=True)
```
