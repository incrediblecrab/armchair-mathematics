```python
from functools import cache, reduce
from itertools import combinations, permutations
from collections import Counter
from operator import or_, and_
from math import comb
import sympy as sp

# Sum more of each deficient fiber before testing it. If a transverse
# height e occurs in just one factor type F, fixing its total k among m
# labeled copies gives exactly binom(m,k) F_0^(m-k) F_1^k. The discarded
# Laurent monomial translates the entire row by the same amount. Repeat,
# allowing arbitrary independent multiplicities of the residual factors.
# Stop if the remaining fibers split, or if the whole height product and
# its direction embed, up to bit relabeling/complementation, in proven A4.
@cache
def tris(a,b):
    if b-a<=2:return ((),)
    return tuple(tuple(sorted(L+R+tuple(x for x in ((a,k),(k,b)) if x[1]-x[0]>1)))
                 for k in range(a+1,b) for L in tris(a,k) for R in tris(k,b))
def canon(T,N):
    return min(tuple(sorted(tuple(sorted(((a*s+k)%N,(b*s+k)%N))) for a,b in T))
               for s in (-1,1) for k in range(N))
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b
@cache
def indices(m):return tuple(i for i in range(m.bit_length()) if m>>i&1)
def bitset(v):return sum(1<<i for i in v)
@cache
def span(F):return reduce(or_,F,0)
@cache
def factor(F):
    common=reduce(and_,F)
    if common:return factor(tuple(x^common for x in F))
    m=span(F)
    if not m:return ()
    assert 0 in F
    s=(m-1)&m
    while s:
        if s&(m&-m):
            A=tuple(sorted({x&s for x in F}));B=tuple(sorted({x&(m^s) for x in F}))
            if len(A)*len(B)==len(F):return tuple(sorted(factor(A)+factor(B)))
        s=(s-1)&m
    return (F,)
def norm(F):return tuple(sorted(set(F)))
def vcanon(v):return min(v,tuple(-a for a in v))
def geometry(T):
    n=len(T);N=n+3;U=tris(0,N-1)
    bd={(0,N-1)}|{(i,i+1) for i in range(N-1)}
    B=sp.zeros(n);nodes=[]
    for a,b,c in combinations(range(N),3):
        F=((a,b),(b,c),(a,c))
        if not all(x in bd or x in T for x in F):continue
        nodes.append(tuple(T.index(x) for x in F if x in T))
        for x,y in zip(F,F[1:]+F[:1]):
            if x in T and y in T:
                i,j=T.index(x),T.index(y);B[i,j]+=1;B[j,i]-=1
    I=B.inv();V=tuple(tuple(map(int,I[:,j])) for j in range(n))
    X=sorted({x for t in U for x in t}-set(T))
    E={x:{tuple(int(i==j) for j in range(n)):1} for i,x in enumerate(T)}
    E.update({x:{(0,)*n:1} for x in bd})
    def ex(x):
        if x not in E:
            a,c=x;j,(b,d)=next((j,y) for j,y in enumerate(T) if cross(x,y))
            arc=lambda i,k:tuple(sorted((i,k)))
            P=Counter()
            for u,v in ((arc(a,b),arc(c,d)),(arc(a,d),arc(b,c))):
                for f,l in ex(u).items():
                    for g,r in ex(v).items():
                        P[tuple(f[i]+g[i]-(i==j) for i in range(n))]+=l*r
            E[x]=P
        return E[x]
    fac={}
    for x in X:
        F=ex(x);assert set(F.values())=={1}
        H=[tuple(map(int,I*sp.Matrix(k))) for k in F]
        lo=tuple(map(min,zip(*H)))
        assert all(z-w in (0,1) for f in H for z,w in zip(f,lo))
        fac[x]=norm(bitset(i for i,(z,w) in enumerate(zip(f,lo)) if z>w) for f in H)
    supports=set()
    for t in U:
        F=tuple(x for x in t if x in fac)
        for k in range(len(F)+1):supports.update(combinations(F,k))
    return B,V,nodes,fac,supports,E

def compress(S,v):
    coords=indices(reduce(or_,(span(F) for F in S),0))
    def p(m):return bitset(i for i,j in enumerate(coords) if m>>j&1)
    return tuple(sorted(norm(p(m) for m in F) for F in S)),vcanon(tuple(v[i] for i in coords))

# Build an exact dictionary of small-rank systems. Retain the joint
# target support, not each factor separately: compatibility matters.
small=set()
for T in tris(0,6):
    if T!=canon(T,7):continue
    B,V,nodes,fac,supports,_=geometry(T)
    for S0 in supports:
        if not S0:continue
        S=norm(fac[x] for x in S0);m=reduce(or_,(span(F) for F in S))
        for v in V:
            if any(a and not m>>i&1 for i,a in enumerate(v)):continue
            F0,v0=compress(S,v);k=len(v0)
            for pp in permutations(range(k)):
                lut=tuple(bitset(pp[i] for i in indices(t)) for t in range(1<<k))
                F1=tuple(norm(lut[t] for t in F) for F in F0)
                v1=[0]*k
                for i,z in enumerate(v0):v1[pp[i]]=z
                for c in range(1<<k):
                    F2=norm(norm(t^(span(F)&c) for t in F) for F in F1)
                    if any(F[0]!=0 for F in F2):continue
                    small.add((F2,vcanon(tuple(-a if c>>i&1 else a for i,a in enumerate(v1)))))
print("exact Ptolemy A4 embeddings, signed-coordinate and support/direction keys",len(small),flush=True)

def classify(T):
    n=len(T);B,V,nodes,fac,supports,E=geometry(T)
    branches=[(i,tuple((1<<a)|(1<<b) for a,b in combinations(nd,2)))
              for i,nd in enumerate(nodes) if len(nd)==3]
    if not branches:return Counter(),None
    paths=[]
    for m in range(1,1<<n):
        d=[sum(m>>e&1 for e in nd) for nd in nodes]
        if max(d)<=2 and d.count(1)==2:paths.append(m)
    @cache
    def allowed(F):
        # Check the precise order-ideal premise, directly on every original
        # and residual one-copy Ptolemy table used in this computation.
        p=span(F);assert p in paths
        constraints=[]
        for a,b in combinations(indices(p),2):
            if not B[a,b]:continue
            states={(x>>a&1,x>>b&1) for x in F}
            absent={(0,1),(1,0)}-states
            assert len(absent)==1
            constraints.append((a,b,absent.pop()))
        assert F==tuple(x for x in range(1<<n) if x&p==x and
                        all((x>>a&1,x>>b&1)!=no for a,b,no in constraints))
        return bitset(m for m in paths if m&p==m)
    @cache
    def split(h,j):
        v=V[j]
        if any(z and not h>>(1<<i)&1 for i,z in enumerate(v)):return True
        roots=[i for i,turns in branches if all(h>>m&1 for m in turns)]
        if not roots:return True
        if len(roots)>1:return False  # conservative; never an exclusion
        rows=[]
        for i,nd in enumerate(nodes):
            if i==roots[0]:continue
            pairs=[(a,b) for a,b in combinations(nd,2) if h>>((1<<a)|(1<<b))&1]
            for t in range(1<<len(nd)):
                sg={e:(-1 if t>>k&1 else 1) for k,e in enumerate(nd)}
                if all(sg[a]!=sg[b] for a,b in pairs):break
            else:raise AssertionError
            rows.append(tuple(sg.get(e,0) for e in range(n)))
        w=[sum(a*b for a,b in zip(r,v)) for r in rows]
        cols=[]
        for m in paths:
            if h>>m&1:
                f=[sum(r[i] for i in indices(m)) for r in rows]
                ep=tuple((i,z) for i,z in enumerate(f) if z)
                assert 1<=len(ep)<=2 and all(abs(z)==1 for i,z in ep)
                cols.append(ep)
        for C in range(1,1<<n):
            if not sum(w[i] for i in indices(C))%2:continue
            adj=[[] for _ in range(n)];half=set()
            for ep in cols:
                i,s=ep[0]
                if len(ep)==1:
                    if not C>>i&1:half.add(i)
                else:
                    k,t=ep[1]
                    if (C>>i^C>>k)&1:continue
                    adj[i].append((k,-s*t));adj[k].append((i,-s*t))
            orient={};possible=True
            for i in range(n):
                if i in orient:continue
                orient[i]=1;cc=[i];unbalanced=False
                for u in cc:
                    for k,g in adj[u]:
                        if k not in orient:orient[k]=orient[u]*g;cc.append(k)
                        elif orient[k]!=orient[u]*g:unbalanced=True
                if not unbalanced and half.isdisjoint(cc) and sum(orient[k]*w[k] for k in cc):
                    possible=False;break
            if possible:return False
        return True
    @cache
    def route(S,j):
        h=reduce(or_,map(allowed,S),0)
        if split(h,j):return ("split",)
        v=V[j];m=reduce(or_,(span(F) for F in S),0)
        if m.bit_count()<=4 and compress(S,v) in small:return ("A4",)
        for e,z in enumerate(v):
            if z:continue
            owners=[F for F in S if span(F)>>e&1]
            if len(owners)!=1:continue
            F=owners[0]
            Q=norm(tuple(G for G in S if G!=F)+
                   tuple(G for b in (0,1) for G in factor(tuple(x for x in F if x>>e&1==b))))
            rest=route(Q,j)
            if rest:return (e,)+rest
        return ()
    cnt=Counter();example=None
    for supp in sorted(supports):
        if len(supp)<3:continue
        S=norm(fac[x] for x in supp);h=reduce(or_,map(allowed,S),0)
        for j in range(n):
            if split(h,j):continue
            R=route(S,j)
            key=(len(supp),R[-1] if R else "open")
            cnt[key]+=1
            if R and (example is None or (len(R),len(supp))>example[0]):
                example=((len(R),len(supp)),T,supp,T[j],R)
    route.cache_clear();split.cache_clear();allowed.cache_clear()
    return cnt,example

total=Counter();best=None
for T in sorted(t for t in tris(0,8) if t==canon(t,9)):
    cnt,z=classify(T);total.update(cnt)
    if z and (best is None or z[0]>best[0]):best=z
    if cnt:print("A6",T,"previously nonsplitting -> now certified",
                 sum(c for (k,key),c in cnt.items() if key!="open"),"remaining",
                 sum(c for (k,key),c in cnt.items() if key=="open"),flush=True)
assert [sum(v for (k,s),v in total.items() if k==d) for d in (3,4,5,6)]==[926,4658,7072,3336]
print("A6 residual classification by active support size and certificate",sorted(total.items()),flush=True)
print("longest successful private-height reduction",best,flush=True)
if best:
    _,T,S,direction,R=best
    _,_,_,_,_,E=geometry(T)
    j=T.index(direction);P={(0,)*6:1}
    for x in S:
        for _ in range(2):
            Q=Counter()
            for f,c in P.items():
                for g,a in E[x].items():Q[tuple(i+k for i,k in zip(f,g))]+=c*a
            P=Q
    worst=None;rows=0
    for f,l in P.items():
        h=tuple(z+(i==j) for i,z in enumerate(f))
        g=tuple(z+2*(i==j) for i,z in enumerate(f))
        if g not in P:continue
        m,r=P.get(h,0),P[g];rows+=1
        assert m*m>=l*r
        if worst is None or m*m*worst[1]<worst[0]*l*r:worst=(m*m,l*r,h,(l,m,r))
    print("independent Laurent check for displayed support, every power two:",
          "nontrivial triples",rows,"minimum witness",worst)
```
