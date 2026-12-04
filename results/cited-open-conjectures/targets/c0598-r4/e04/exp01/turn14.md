```python
from itertools import combinations, combinations_with_replacement, product
from functools import reduce, lru_cache
from operator import or_, and_
from collections import Counter
import time

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def add(A,m):
    return tuple(a|((m>>i&1)<<len(A)) for i,a in enumerate(A))+(m,)

def p6(A):
    def go(v,u,f,d):
        nxt=A[v]&~(u|f)
        if d==5:return bool(nxt)
        return any(go(w,u|1<<w,f|A[v],d+1) for w in bits(nxt))
    return any(go(v,1<<v,0,1) for v in range(len(A)))

def cores(h):
    H=(1<<h)-1
    base=add(add(tuple(1<<((i-1)%h)|1<<((i+1)%h) for i in range(h)),0),1<<h)
    opts={m:[(s,e) for s,e in product(range(2),repeat=2)
             if not p6(add(base,m|((1<<(1-s)|e<<s)<<h)))]
          for m in range(1,H+1) if m.bit_count()<=2}
    ds=[tuple(sum(1<<((d+s*i)%h) for i in bits(m)) for m in range(H+1))
        for d in range(h) for s in (-1,1)]
    for c in combinations([m for m in opts if opts[m]],3):
        if reduce(or_,c)!=H or min(tuple(sorted(p[m] for m in c)) for p in ds)!=c:continue
        ps={tuple(c.index(p[m]) for m in c) for p in ds if {p[m] for m in c}==set(c)}
        for ass in product(*(opts[m] for m in c)):
            sym=[(tuple((ass[i][0]^sw,ass[i][1]) for i in p),p) for p in ps for sw in (0,1)]
            if min(t for t,p in sym)!=ass:continue
            autos=[p for t,p in sym if t==ass]
            opt=[(i,j) for i,j in combinations(range(3),2) if ass[i][0]==ass[j][0]]
            for ee in range(1<<len(opt)):
                E={v for k,v in enumerate(opt) if ee>>k&1}
                if any(sum(1<<opt.index(tuple(sorted((p[i],p[j])))) for i,j in E)<ee
                       for p in autos):continue
                A=base
                for j,(s,e) in enumerate(ass):
                    m=c[j]|((1<<(1-s)|e<<s)<<h)
                    A=add(A,m|sum(1<<(h+2+i) for i in range(j)
                                  if ass[i][0]!=s or (i,j) in E))
                if not p6(A):
                    sides=tuple(1<<(h+s)|sum(1<<(h+2+i) for i in range(3) if ass[i][0]==s)
                                for s in range(2))
                    yield (c,ass,ee),A,sides

@lru_cache(None)
def cols(n):
    T=(1<<(1<<n))-1
    return tuple((T//((1<<(1<<i))+1))<<(1<<i) for i in range(n))

def board(A,sides,h):
    n=len(A);H=(1<<h)-1;B=sides[0]|sides[1]
    full=(1<<(1<<n))-1
    col=cols(n)
    @lru_cache(None)
    def cube(t,hits):
        if not t:return full
        b=t&-t;z=col[b.bit_length()-1]
        return cube(t^b,hits&~b)&(z if hits&b else ~z)
    ps=[[(0,0,0)]]+[[] for _ in range(5)]
    def walk(v,U,F,hd,d):
        ps[d].append((U,hd,F|A[v]))
        if d<5:
            for w in bits(A[v]&~(U|F)):walk(w,U|1<<w,F|A[v],hd,d+1)
    for v in range(n):walk(v,1<<v,0,1<<v,1)
    def arms(l):
        return {(u|v,h,k) for j in range(l+1) for u,h,nu in ps[j]
                for v,k,nv in ps[l-j] if not (u|nu)&v}
    ok=full
    for t,i,j in arms(5):ok &= ~cube(t,i|j)
    ms=tuple(bits(ok))
    contacts=[sum(1<<(n+i) for i,m in enumerate(ms) if m>>v&1) for v in range(n)]
    ext=((1<<len(ms))-1)<<n
    @lru_cache(None)
    def face(t,hits):
        if not t:return ext
        b=t&-t;z=contacts[b.bit_length()-1]
        return face(t^b,hits&~b)&(z if hits&b else ~z)
    adj=[a|1<<v|contacts[v] for v,a in enumerate(A)]+[ext|m for m in ms]
    for t,i,j in arms(4):
        u,v=face(t,i),face(t,j)
        if v:
            for r in bits(u):adj[r]&=~v
    # In S=G-N[H], a biclique vertex d hitting H is uniform on every
    # component of S: a boundary edge y-x with x~d, y!~d would extend
    # by d and hit,miss,miss on H to an induced P6. Such a hole triple
    # exists for every nonempty admissible sparse mask on C5 and C6.
    def has_arm(m):
        return any(m>>i&1 and not (m>>((i+1)%h)&1 or m>>((i+2)%h)&1)
                   for i in range(h))
    choices=[(i,m,s) for i,m in enumerate(ms,n) if (m&H).bit_count()<=2
             for s in (0,1) if m&sides[1-s]==sides[1-s]]
    assert all(not m&H or has_arm(m&H) for i,m,s in choices)
    assert all(not A[v]&H or has_arm(A[v]&H) for v in bits(B))
    pots=reduce(or_,(1<<i for i,m,s in choices),0)
    hitting=reduce(or_,(1<<i for i,m,s in choices if m&H),0)
    named_hitting=sum(1<<v for v in bits(B) if A[v]&H)
    # All hole-missing biclique vertices are in the same S-component as
    # the anchors. This component sees every hole-hitting biclique vertex,
    # since each sees the opposite anchor. Every other S-component must
    # be dominated vertexwise (hence componentwise) by hole-hitting members.
    valid=(1<<len(adj))-1
    req={}
    for i,m in enumerate(ms,n):
        if not m&H and not m&named_hitting:
            req[i]=adj[i]&hitting
        elif not m&B:
            req[i]=adj[i]&pots
        if i in req and not req[i]:
            valid&=~(1<<i)
    req={i:z for i,z in req.items() if z}
    cube.cache_clear();face.cache_clear()
    return ms,adj,valid,choices,req

@lru_cache(None)
def layout(n):
    C=tuple(combinations_with_replacement(range(n),3)); L={c:i for i,c in enumerate(C)}
    T=tuple((x,y,z) for x in range(n) for y,z in combinations_with_replacement(range(n),2))
    S=tuple((x,y,z) for x,y in combinations_with_replacement(range(n),2) for z in range(n))
    return C,L,T,{c:i for i,c in enumerate(T)},S,{c:i for i,c in enumerate(S)}

class Game:
    def __init__(self,A,sides,h):
        self.n=n=len(A)
        self.C,self.L,T,TL,S,SL=layout(n)
        self.ms,self.adj,self.valid,self.choices,self.req=board(A,sides,h)
        self.W=[self.valid&~(self.adj[x]|self.adj[y]|self.adj[z]) for x,y,z in self.C]
        D=[list(bits(a|1<<v)) for v,a in enumerate(A)]
        self.layers=(
            [tuple(self.L[tuple(sorted((i,y,z)))] for i in D[x]) for x,y,z in T],
            [tuple(TL[x,min(i,z),max(i,z)] for i in D[y]) for x,y,z in S],
            [tuple(SL[x,y,i] for i in D[z]) for x,y,z in self.C])
    def settle(self):
        for d in range(100):
            W=self.W
            if not any(W):return d
            def back(w):
                a=0
                for r in bits(w):
                    a|=self.adj[r]
                    if (a&self.valid)==self.valid:break
                return a
            b={w:back(w) for w in set(W)}
            Q=[b[w] for w in W]
            for layer in self.layers:Q=[reduce(and_,map(Q.__getitem__,v)) for v in layer]
            V=[w&q for w,q in zip(W,Q)]
            if V==W:return d
            self.W=V
        raise AssertionError("iteration limit")

def solve(A,sides,h):
    P=Game(A,sides,h)
    P.settle()
    n=P.n; nh=(1<<n)-1; ix={m:n+i for i,m in enumerate(P.ms)}
    reqmask=sum(1<<r for r in P.req)
    children=[]
    used=reduce(or_,P.W,0)
    for j,m,s in P.choices:
        roots=[r for r,z in P.req.items() if z>>j&1 and used>>r&1]
        if not roots:continue
        ss=list(sides);ss[s]|=1<<n
        G=Game(add(A,m),tuple(ss),h)
        mp=list(range(n))+[j]+[ix[z&nh] for z in G.ms]
        groups=[0]*len(P.adj)
        for i,k in enumerate(mp):groups[k]|=1<<i
        relevant=[(r,groups[r]&G.adj[n]&G.valid) for r in roots]
        relevant=[(r,z) for r,z in relevant if z]
        if relevant:children.append((G,[G.L[c] for c in P.C],groups,relevant))
    epochs=[]
    for epoch in range(1,51):
        old=P.W[:]
        feasible=[0]*len(old)
        for G,ci,groups,rel in children:
            lift={}
            for i,w in zip(ci,old):
                if w not in lift:lift[w]=reduce(or_,(groups[r] for r in bits(w)),0)
                G.W[i]&=lift[w]
            G.settle()
            proj={}
            for i,j in enumerate(ci):
                w=G.W[j]
                if w not in proj:proj[w]=sum(1<<r for r,b in rel if b&w)
                feasible[i]|=proj[w]
        P.W=[w&(~reqmask|v) for w,v in zip(old,feasible)]
        direct=sum(w.bit_count()-v.bit_count() for w,v in zip(old,P.W))
        d=P.settle()
        i=min(range(len(old)),key=lambda i:P.W[i].bit_count())
        epochs.append((direct,d,P.W[i].bit_count(),sum(bool(w>>ix[0]&1) for w in P.W)))
        if not P.W[i] or P.W==old:break
    else:raise AssertionError("outer iteration limit")
    c=P.C[i]
    return len(children),epochs,c,[(P.ms[r-n] if r>=n else ("named",r)) for r in bits(P.W[i])][:8]

for h in (5,6):
    start=time.monotonic();rows=list(cores(h))
    assert len(rows)=={5:9,6:5}[h]
    for key,A,sides in rows:
        k,ep,c,rs=solve(A,sides,h)
        print("C",h,"core",key,"dominator children",k,
              "epochs (direct deletions, ordinary rounds, best survivor count, zero placements)",
              ep,"best placement",c,"first surviving types",rs,flush=True)
    print("seconds",round(time.monotonic()-start,1),flush=True)
```
