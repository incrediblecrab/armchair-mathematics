```python
from functools import cache
from math import comb, gcd
from fractions import Fraction
import sympy as sp

@cache
def rank(i,j):
    return min(3,min(i,2)+j)

@cache
def cyclic(i,j):
    r=rank(i,j)
    return (not i or rank(i-1,j)==r) and (not j or rank(i,j-1)==r)

@cache
def H(i,j):
    r=rank(i,j)
    if i and rank(i-1,j)<r:
        return H(i-1,j)
    if j and rank(i,j-1)<r:
        return H(i,j-1)
    v=i+j-r
    if not v:
        return (1,)
    z=[0]*(v+2)
    z[v]=(-1)**v
    z[v+1]=-z[v]
    for a in range(i+1):
        for b in range(j+1):
            if (a,b)==(i,j) or not cyclic(a,b):
                continue
            d=v-a-b+rank(a,b)
            c=(-1)**(d+1)*comb(i,a)*comb(j,b)
            for k,val in enumerate(H(a,b)):
                w=c*val
                z[k]+=w
                z[k+d+1]-=w
    for k in range(1,len(z)):
        z[k]+=z[k-1]
    assert z[v:]==[0,0] and z[:v]==z[:v][::-1]
    return tuple(z[:v])

def gamma(h):
    b=list(h)
    d=len(b)-1
    g=[]
    for k in range(d//2+1):
        v=b[k]
        g.append(v)
        for t in range(d-2*k+1):
            b[k+t]-=v*comb(d-2*k,t)
    assert not any(b)
    return tuple(g)

def model(n):
    return {l:gamma(H(l,n-l)) for l in range(2,n)}

def evals(G,p,q):
    # q^m G(p/q) for a whole list of equal formal degree m.
    m=len(G[2])-1
    if q==0:
        return {l:(-1)**m*g[-1] for l,g in G.items()}
    w=[p**j*q**(m-j) for j in range(m+1)]
    return {l:sum(a*b for a,b in zip(w,g)) for l,g in G.items()}

def passes(n,val,sgn):
    # Condition on an actual largest line L. Every OTHER long line has
    # size s<=min(L,n-L+1), consumes C(s,2) remaining pairs, and consumes
    # at least C(s-1,2) pairs disjoint from L.
    N=comb(n,2)
    v={l:sgn*a for l,a in val.items()}
    if min(v.values())<=0:
        return False
    delta={s:v[s]-v[2] for s in range(3,n)}
    for L in range(3,n):
        h=v[L]
        R=N-comb(L,2)
        B=comb(n-L,2)
        smax=min(L,n-L+1)
        if all(h*comb(s,2)+R*delta[s]>0 for s in range(3,smax+1)):
            continue
        if all(h*comb(s-1,2)+B*delta[s]>0 for s in range(3,smax+1)):
            continue
        return False
    return True

def separators(n,G):
    m=len(G[2])-1
    if not passes(n,evals(G,0,1),1) or not passes(n,evals(G,-1,0),(-1)**m):
        return None, "endpoint"
    for mesh in (1,4,16):
        S=[]
        for e in range(-2*n, n+1):
            for j in range(mesh,2*mesh):
                if len(S)>=m-1:
                    return S,mesh
                t=Fraction(-j*2**max(0,e),mesh*2**max(0,-e))
                if passes(n,evals(G,t.numerator,t.denominator),(-1)**(len(S)+1)):
                    S.append(t)
        if len(S)>=m-1:
            return S,mesh
    return None,("mesh",len(S),m-1)

x=sp.Symbol("x")
def report_virtual():
    n,l=15,12
    G=model(n)
    c,N=comb(l,2),comb(n,2)
    g=[c*a+N*(b-a) for a,b in zip(G[2],G[l])]
    f=sp.Poly.from_list(g[::-1],x,domain=sp.ZZ).primitive()[1]
    s=f.sqf_part()
    print("virtual n=15 ell=12; pair-budget multiplicity",Fraction(N,c),
          "primitive gamma ascending",f.all_coeffs()[::-1],
          "degree, square-free degree, distinct negative, distinct real",
          (f.degree(),s.degree(),s.count_roots(-sp.oo,0),s.count_roots(-sp.oo,sp.oo)),
          flush=True)
report_virtual()

summary={}
for n in range(5,51):
    G=model(n)
    S,how=separators(n,G)
    summary.setdefault(str(how),[]).append(n)
    if n in (10,12,15,20,30,40,50) or S is None:
        print("n",n,"mesh",how,"common separators from 0 towards -infinity",
              None if S is None else [str(t) for t in S],flush=True)
print("conditioned-histogram certificate summary",summary)
```
