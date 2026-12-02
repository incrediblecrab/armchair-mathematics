```python
from math import comb, gcd
from functools import cache
from fractions import Fraction
import numpy as np
import sympy as sp

@cache
def Q(q,a,b):
    if b<0 or b>a: return 0
    if b==0 or b==a: return 1
    return Q(q,a-1,b-1)+q**b*Q(q,a-1,b)

def below(q,a,h,b):
    for v in range(min(b,h)+1):
        c=comb(h,v)*sum((-1)**i*comb(h-v,i)*Q(q,a-v-i,b-v-i)
                         for i in range(min(h-v,b-v)+1))
        assert c>=0
        if c: yield (b,v),c

# Independent calculation at actual parameters: form the compressed zeta
# matrix, invert it for mu, then reverse/sign chi and invert its reduction.
# Neither the first-old-flat decomposition nor the T recurrence is used.
def definition_gamma(d,q,k,m,n):
    r=d+k
    top=(d,d+1)
    types=[p for b in range(d) for p,c in below(q,*top,b)]+[top]
    low={}
    span={}
    booleans={}
    active=set()
    for U in types:
        a,h=U
        e=h*m+((q**a-1)//(q-1)-h)*n
        low[U]={p:c for b in range(a) for p,c in below(q,a,h,b)}
        span[U]=[comb(e,j)-sum(c*span[V][j] for V,c in low[U].items())
                 for j in range(r)]
        assert min(span[U])>=0
        booleans[U]=[sum(c*span[V][j] for V,c in (low[U]|{U:1}).items()
                         if j<V[0]+k) for j in range(r)]
        if e>=a+k: active.add(U)
    assert top in active
    bs=[j for j,c in enumerate(booleans[top]) if c]
    keys=sorted([(j,'B',j) for j in bs]+[(a+k,'P',(a,h)) for a,h in active])
    ranks=[v[0] for v in keys]
    s=len(keys)
    Z=np.zeros((s,s),dtype=object)
    for j,(b,typ,U) in enumerate(keys):
        for i,(a,kind,V) in enumerate(keys[:j+1]):
            if typ=='B':
                Z[i,j]=comb(b,a) if kind=='B' else 0
            elif kind=='B':
                Z[i,j]=booleans[U][a]
            else:
                Z[i,j]=1 if V==U else low[U].get(V,0)
    identity=np.eye(s,dtype=int).astype(object)
    mu=identity.copy()
    for j in range(1,s):
        mu[:j,j]=-mu[:j,:j]@Z[:j,j]
    assert np.array_equal(mu@Z,identity)
    gap=np.array([[max(0,b-a) for b in ranks] for a in ranks],dtype=object)
    sign=(-1)**gap
    xs=[0]+list(range(-2,-r-1,-1))+[-1]
    vals=[]
    for x in xs:
        K=((mu*(x**gap))@Z)*sign
        off=K-identity
        assert not np.any(off%(x-1))
        reduced=off//(x-1)-identity
        H=np.zeros(s,dtype=object)
        H[0]=1
        for j in range(1,s):
            H[j]=H[:j]@reduced[:j,j]
        assert np.array_equal(H@reduced,-identity[0])
        vals.append(H[-1])
    D=(r-1)//2
    basis=sp.Matrix([[x**i*(1+x)**(r-1-2*i) for i in range(D+1)] for x in xs])
    g=basis[:D+1,:].inv()*sp.Matrix(vals[:D+1])
    assert basis*g==sp.Matrix(vals) and all(z.is_Integer for z in g)
    return tuple(map(int,g))

def prim(p):
    while p and not p[-1]: p.pop()
    if not p: return []
    c=gcd(*p)
    return [v//c for v in p]

def sturm(g):
    a=prim(list(g))
    b=prim([i*a[i] for i in range(1,len(a))])
    S=[a]
    while b:
        S.append(b)
        while a and len(a)>=len(b):
            shift=len(a)-len(b)
            c=a[-1]*(1 if b[-1]>0 else -1)
            a=[v*abs(b[-1]) for v in a]
            for i,z in enumerate(b): a[shift+i]-=c*z
            a=prim(a)
        a,b=b,[-v for v in a]
    def var(v):
        t=[z>0 for z in v if z]
        return sum(x!=y for x,y in zip(t,t[1:]))
    return len(S[-1])-1,var([(-1)**(len(p)-1)*p[-1] for p in S]),var([p[0] for p in S])

for par,expect in [
        ((3,2,3,1,1),(6,270,634)),((3,2,3,1,2),(125,4569,9267)),
        ((3,2,3,2,1),(252,8903,17674)),
        ((5,2,1,17,1),(46002560,1196622544,1980092756)),
        ((7,4,6,1,10000),None),((9,3,7,10000,1),None)]:
    g=definition_gamma(*par)
    assert expect is None or g==expect
    print("direct double incidence inversion",par,"gamma",g,"gcd degree/V-/V0",sturm(g),flush=True)
    if par==(5,2,1,17,1):
        A,B,C=g
        print("sharp normalized minimizer: D",B*B-4*A*C,"H ascending",
              (A,5*A+B,10*A+3*B+C,10*A+3*B+C,5*A+B,A),flush=True)

# Include the boundary convention k=0 separately: weights then do not change
# the lattice. Use G_q(q*u); scaling is important as q grows. Certify the
# entire q-tail by Newton coefficients, and smaller field sizes by Sturm.
def mul(p,f):
    w=[0]*(len(p)+len(f)-1)
    for i,c in enumerate(p):
        for j,h in enumerate(f): w[i+j]+=c*h
    return tuple(w)

@cache
def geom(s):
    return tuple((-1)**i*comb(s-i,i) for i in range(s//2+1))

@cache
def pg(q,a,aug):
    if not a: return (1,)
    p=[0]*((a-1+aug)//2+1)
    for b in range(a):
        s=(-1)**(a-b+1)*Q(q,a,b)
        for i,c in enumerate(mul(pg(q,b,1),geom(a-b-1+aug))): p[i]+=s*c
    return tuple(p)

for r in range(6,17):
    D=(r-1)//2
    limit=[comb(r-1-i,i) for i in range(D+1)]
    roots=np.sort(np.roots(limit[::-1]).real)
    cuts=[Fraction(float(-np.sqrt(a*b))).limit_denominator(2048)
          for a,b in zip(roots,roots[1:])]
    forms=[[int(i==j) for i in range(D+1)] for j in (0,D)]+[
        [(-1)**(D-j)*t.numerator**i*t.denominator**(D-i) for i in range(D+1)]
        for j,t in enumerate(cuts,1)]
    forms=np.array(forms,dtype=object).T
    # Degree <= C(r,2) in q before scaling by q^i, by the Gaussian
    # recurrence. Test an additional layer beyond this proven bound.
    bound=comb(r,2)+D
    for start in (2,4,8,16,32,64,128,256,512,1024,2048):
        A=np.array([[z*q**i for i,z in enumerate(pg(q,r,0))]
                    for q in range(start,start+bound+2)],dtype=object)
        for j in range(1,len(A)): A[j:]=A[j:]-A[j-1:-1]
        assert not np.any(A[-1])
        V=A@forms
        if np.all(V>=0) and np.all(V[0]>0): break
    else:
        print("no k=0 tail certificate",r,flush=True)
        continue
    for q in range(2,start):
        assert sturm(pg(q,r,0))==(0,D,0)
    if r in (6,16):
        assert definition_gamma(r,2,0,3,1)==pg(2,r,0)
    print("k=0 rank",r,"all q>=2; Sturm below",start,"tail cuts in t/q",
          tuple(map(str,cuts)),flush=True)
```
