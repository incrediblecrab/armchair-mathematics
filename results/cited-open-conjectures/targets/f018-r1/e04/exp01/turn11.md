```python
from functools import cache
from itertools import combinations
from collections import Counter
from math import prod
import numpy as np
import sympy as sp

# A degree-d nonsplit can be realized on at most d copies before padding.
# Rather than choosing one realization, expand every compatible monomial
# through degree 8 whose segment set uses all three turns at a branch.
# This includes merged components, every ideal context, and all paddings
# within the degree bound. Test every row, including missing midpoints.
@cache
def tris(a,b):
    if b-a<=2: return ((),)
    return tuple(tuple(sorted(L+R+tuple(x for x in ((a,k),(k,b)) if x[1]-x[0]>1)))
                 for k in range(a+1,b) for L in tris(a,k) for R in tris(k,b))
def canon(T,N):
    return min(tuple(sorted(tuple(sorted(((s*a+k)%N,(s*b+k)%N))) for a,b in T))
               for s in (-1,1) for k in range(N))
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b

def setup(T):
    n=len(T);N=n+3;B=sp.zeros(n);branches=[]
    bd={(0,N-1)}|{(i,i+1) for i in range(N-1)}
    for a,b,c in combinations(range(N),3):
        F=((a,b),(b,c),(a,c))
        if not all(x in T or x in bd for x in F):continue
        if all(x in T for x in F):branches.append(tuple(T.index(x) for x in F))
        for x,y in zip(F,F[1:]+F[:1]):
            if x in T and y in T:
                i,j=T.index(x),T.index(y);B[i,j]+=1;B[j,i]-=1
    return B,branches,bd

@cache
def row_slices(shape,v):
    if any(w<=2*abs(z) for w,z in zip(shape,v)):return None
    return tuple(tuple(slice(abs(z)+e*z,w-abs(z)+e*z) for w,z in zip(shape,v))
                 for e in (-1,0,1))

def screen(T,D):
    n=len(T);N=n+3;U=tris(0,N-1)
    B,br,bd=setup(T)
    if not br:return
    I=B.inv();V=[tuple(map(int,I[:,j])) for j in range(n)]
    X=sorted(set(x for A in U for x in A)-set(T));ix={x:i for i,x in enumerate(X)}
    path=[tuple(int(cross(x,y)) for y in T) for x in X]
    turns=[tuple((a,b) for a,b in combinations(nd,2)) for nd in br]
    E={x:{tuple(int(i==j) for j in range(n)):1} for i,x in enumerate(T)}
    E.update({x:{(0,)*n:1} for x in bd})
    def ex(x):
        if x not in E:
            a,c=x;j,(b,d)=next((i,y) for i,y in enumerate(T) if cross(x,y))
            arc=lambda i,k:tuple(sorted((i,k)))
            P=Counter()
            for u,v in [(arc(a,b),arc(c,d)),(arc(a,d),arc(b,c))]:
                for f,s in ex(u).items():
                    for g,t in ex(v).items():
                        P[tuple(f[i]+g[i]-(i==j) for i in range(n))]+=s*t
            E[x]=P
        return E[x]
    steps=[];gs=[]
    for i,x in enumerate(X):
        P=ex(x);assert set(P.values())=={1}
        H=[tuple(map(int,I*sp.Matrix(k))) for k in P]
        lo=tuple(map(min,zip(*H)));gs.append(tuple(map(int,B*sp.Matrix(lo))))
        steps.append(tuple(tuple(a-b for a,b in zip(h,lo)) for h in H))
        assert tuple(map(max,zip(*steps[-1])))==path[i]
        assert all(z in (0,1) for s in steps[-1] for z in s)
    assert max(map(len,steps))**D<2**63
    @cache
    def slices(i,shape):
        return tuple(tuple(slice(a,a+b) for a,b in zip(st,shape)) for st in steps[i])
    def mul(F,i):
        G=np.zeros(tuple(a+b for a,b in zip(F.shape,path[i])),dtype=np.int64)
        for sl in slices(i,F.shape):G[sl]+=F
        return G

    supports=set()
    for A in U:
        F=tuple(sorted(ix[x] for x in A if x in ix))
        for k in range(3,len(F)+1):
            supports.update(combinations(F,k))
    supports=sorted(S for S in supports if any(
        all(any(path[i][a] and path[i][b] for i in S) for a,b in turns0)
        for turns0 in turns))
    stats=Counter();examples={};mono=[0]*n
    def example(tag,d,F,j,sl,mask,xs):
        if (tag,d) in examples:return
        idx=tuple(map(int,np.unravel_index(int(np.argmax(mask)),mask.shape)))
        h=tuple(a+abs(z) for a,z in zip(idx,V[j]))
        center=tuple(map(int,B*sp.Matrix(h)+sum((sp.Matrix(gs[i]) for i in xs),sp.zeros(n,1))))
        trip=tuple(int(F[s][idx]) for s in sl)
        examples[tag,d]=(T,T[j],sorted(Counter(X[i] for i in xs).items()),center,trip)
        if tag=="negative":print("COUNTEREXAMPLE",examples[tag,d],flush=True)

    def visit(F,S,js,xs,minimum):
        d=len(xs)
        stats[d,"monomials"]+=1
        # The following extra statistic is just a margin on the same minor:
        # compare against the weakest nontrivial binomial ratio of degree d.
        a=d//2;b=d-a;num=(a+1)*(b+1);den=a*b
        mx=int(F.max())
        small=mx*mx*num<2**63
        for j in js:
            sl=row_slices(F.shape,V[j])
            if sl is None:continue
            l,m,r=(F[s] for s in sl)
            if not small:l,m,r=(v.astype(object) for v in (l,m,r))
            lr=l*r;mm=m*m
            nz=np.count_nonzero(lr)
            stats[d,"triples"]+=int(nz)
            if not nz:continue
            neg=mm<lr
            nf=int(np.count_nonzero(neg));stats[d,"negative"]+=nf
            if nf:example("negative",d,F,j,sl,neg,xs)
            stats[d,"equality"]+=int(np.count_nonzero((mm==lr)&(lr!=0)))
            weak=mm*den<lr*num
            nw=int(np.count_nonzero(weak));stats[d,"below_binomial"]+=nw
            if nw:example("below_binomial",d,F,j,sl,weak,xs)
        if d<D:
            for z in range(minimum,len(S)):
                i=S[z];visit(mul(F,i),S,js,xs+(i,),z)

    for S in supports:
        js=[j for j,v in enumerate(V) if all(not z or any(path[i][k] for i in S)
                                             for k,z in enumerate(v))]
        if not js:continue
        F=np.ones((1,)*n,dtype=np.int64)
        for i in S:F=mul(F,i)
        assert int(F.sum())==prod(len(steps[i]) for i in S)
        visit(F,S,js,S,0)
    slices.cache_clear();row_slices.cache_clear()
    return stats,examples

N=9;D=8
reps=sorted(t for t in tris(0,N-1) if t==canon(t,N) and setup(t)[1])
reps.sort(key=lambda t:(-len(setup(t)[1]),t))
fields=("monomials","triples","equality","negative","below_binomial")
total=Counter();first={}
print("degree cap",D,"fields",fields,flush=True)
for T in reps:
    st,ex=screen(T,D);total.update(st)
    for k,v in ex.items():first.setdefault(k,v)
    print("A6",T,"degree 3..8 combined",tuple(sum(st[d,k] for d in range(3,D+1))
                                                 for k in fields),flush=True)
print("totals by degree",[(d,tuple(total[d,k] for k in fields)) for d in range(3,D+1)])
for k,z in sorted(first.items()):print("exact example",k,z)
```
