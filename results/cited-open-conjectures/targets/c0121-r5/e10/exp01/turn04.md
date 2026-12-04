```python
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb
import sympy as sp

edge = lambda a,b: tuple(sorted((a,b)))
bd = {edge(i,(i+1)%9) for i in range(9)}
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b

@cache
def tri(a,b):
    if b-a<=1: return ((),)
    return tuple(tuple(sorted(L+R+tuple(e for e in ((a,k),(k,b)) if e not in bd)))
                 for k in range(a+1,b) for L in tri(a,k) for R in tri(k,b))
seeds = [tuple(e for e in T if e!=(0,7))+((0,7),)
         for T in sorted(set(tri(0,8))) if (0,7) in T]
assert len(seeds)==132
zero=(0,)*6
unit=[tuple(int(i==j) for i in range(6)) for j in range(6)]
def mul(A,B):
    C=Counter()
    for a,v in A.items():
        for b,w in B.items(): C[tuple(x+y for x,y in zip(a,b))]+=v*w
    return C

def data(T):
    basis=dict(zip(T,unit))
    @cache
    def P(e):
        if e in bd: return Counter({zero:1})
        if e in basis: return Counter({basis[e]:1})
        a,b=e; c,d=next(t for t in (T[-1],)+T[:-1] if cross(e,t))
        A=mul(P(edge(a,c)),P(edge(b,d)))+mul(P(edge(a,d)),P(edge(b,c)))
        return Counter({tuple(x-y for x,y in zip(v,basis[c,d])):w for v,w in A.items()})
    B=sp.zeros(6)
    for a,b,c in combinations(range(9),3):
        F=((a,b),(b,c),(a,c))
        if all(e in bd or e in T for e in F):
            for f,g in zip(F,F[1:]+F[:1]):
                if f in T and g in T:
                    j,k=T.index(f),T.index(g); B[j,k]+=1; B[k,j]-=1
    assert abs(B.det())==1
    V=B.inv()
    mv=lambda h:tuple(map(int,V*sp.Matrix(h)))
    step=[mv(u) for u in unit]
    H=[]; mins=[]
    for u in range(1,7):
        U={mv(h):c for h,c in P((u,8)).items()}
        m=tuple(map(min,zip(*U))); mins.append(m)
        H.append({tuple(a-b for a,b in zip(v,m)):c for v,c in U.items()})
    children=[[] for _ in T]
    for i,(l,r) in enumerate(T[:-1]):
        k=min((k for k,(a,b) in enumerate(T) if k!=i and a<=l<r<=b),
              key=lambda k:T[k][1]-T[k][0])
        children[k].append(i)
    incl=[[] for _ in T]; excl=[[] for _ in T]
    for k,K in enumerate(children):
        assert len(K)<=2
        for i in K:
            l,r=T[i]
            pairs={(h[k],h[i]) for h in H[l] }
            assert pairs in ({(0,0),(1,0),(1,1)},{(0,0),(0,1),(1,1)})
            (incl if (0,1) not in pairs else excl)[k].append(i)
    for u,A in enumerate(H,1):
        active=[i for i,(l,r) in enumerate(T) if l<u<r]
        pred={}
        for bits in product(range(2),repeat=len(active)):
            h=[0]*6
            for i,b in zip(active,bits):h[i]=b
            if (all(h[i]<=h[k] for k in active for i in incl[k] if i in active)
                and all(h[k]<=h[i] for k in active for i in excl[k] if i in active)):
                pred[tuple(h)]=1
        assert pred==A,(T,u,pred,A)
    return B,step,H,mins,incl,excl,P

def coeff(T,I,E,powers,h):
    n=[sum(powers[u-1] for u in range(l+1,r)) for l,r in T]
    if any(not 0<=k<=N for k,N in zip(h,n)):return 0
    C=1
    for i in range(6):
        forced=sum(h[k] for k in I[i])
        forbidden=sum(n[k]-h[k] for k in E[i])
        x=h[i]-forced; y=n[i]-h[i]-forbidden
        if min(x,y)<0:return 0
        C*=comb(x+y,x)
    return C

slopes=Counter(); bad=[]; checks=0; pos=0
for it,T in enumerate(seeds):
    B,S,H,m,I,E,P=data(T)
    for j,d in enumerate(S):
        for i in range(6):
            dx=d[i]-sum(d[k] for k in I[i])
            dy=-d[i]+sum(d[k] for k in E[i])
            slopes[dx,dy]+=1
            if dx*dy>0:bad.append((it,T,j,i,d,dx,dy))
    # Compare the counting formula to every coefficient of a three-spoke
    # product AND every absent coefficient in its possible height box.
    us=tuple(combinations(range(6),3))[it%20]
    powers=[0]*6
    for u,a in zip(us,(1,2,1)):powers[u]=a
    A=Counter({zero:1})
    for u,a in enumerate(powers):
        for _ in range(a): A=mul(A,H[u])
    bounds=[sum(powers[l:r-1]) for l,r in T]
    for h in product(*(range(1+n) for n in bounds)):
        c=coeff(T,I,E,powers,h)
        assert c==A.get(h,0),(T,powers,h,c,A.get(h,0))
        checks+=1;pos+=bool(c)
print("Marked seeds",len(seeds),"single-spoke ideal-polynomial identities",6*len(seeds))
print("Independent product coefficient comparisons (including zero)",checks,"positive",pos)
print("Local binomial slopes (dx,dy):",sorted(slopes.items()))
print("Same-sign obstructions",len(bad),"examples",bad[:3])

# Rebuild the rotated nonfan extremizer directly as a six-variable Laurent
# polynomial; compare complete actual slices with the symbolic binomial row.
T=((0,6),(1,6),(2,6),(3,6),(4,6),(0,7))
*_,P=data(T)
for a,b,c in ((4,1,1),(1,3,4),(5,2,3),(2,5,4)):
    A=Counter({zero:1})
    for f,t in (((6,8),a),((1,8),b),((2,8),c)):
        for _ in range(t):A=mul(A,P(f))
    D=a+b+c
    row=sorted((h[0],v) for h,v in A.items() if h[1:]==(-c,0,0,0,-D))
    assert row==[(k-b,comb(D,k)) for k in range(D+1)]
    print("Nonfan extremizer powers",a,b,c,"fixed",(-c,0,0,0,-D),"row",row)
```
