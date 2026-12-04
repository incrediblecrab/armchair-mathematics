```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, gcd
import sympy as sp

# Two full neighbors of the free load q=h1: their mark counts give
# binomial multipliers, so the remaining group sizes R are CONSTANT.
# Put m=R0+R2-h0, n=h2, d=R2-m-n. Count absent h0-bits with X
# and present h2-bits with Y. The unmarked row is exactly
# [X^m Y^n](t+X(1+t))^R0 (1+Y(1+t))^R1 (X+1+Y)^R2.
# This gives a stable bivariate lift even when the previous D1 is negative.
seed=((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
def edge(i,j):return tuple(sorted((i%9,j%9)))
def cross(e,f):
    a,b=e;c,d=f
    return a<c<b<d or c<a<d<b
wing=[edge(3*i+1,3*i+3) for i in range(3)]
walk={edge(3*i+2-l,3*i+5-r):(i,l,r)
      for i in range(3) for l in (0,1) for r in (0,1)}
D=sorted(set(walk)|set(wing))
def rot(s,k):return tuple(sorted(edge(a+3*k,b+3*k) for a,b in s))
def C(n,k):return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def fac(n):return factorial(n)
def config(s,p,j):
    sh=(j-1)%3;N=[0]*3;L=[0]*3;Z=[0]*3;W=[0]*3
    for e,v in zip(s,p):
        if e in wing:W[(wing.index(e)-sh)%3]+=v
        else:
            i,l,r=walk[e];i=(i-sh)%3
            N[i]+=v;L[i]+=l*v;Z[i]+=r*v
    K=['F' if L[i]==N[i] and Z[i-1]==N[i-1] else
       'L' if L[i] else 'R' if Z[i-1] else 'N' for i in range(3)]
    return sh,N,Z,W,K

# Before substituting z=1+t use P0(t,z) P1(z), where
# P0=sum_i binom(R0,i) t^(R0-i) z^i/(m-i)! and
# P1=sum_j binom(R1,j) z^j/(n-j)!.
# These are matching polynomials (with positive signs) of complete
# bipartite graphs, homogenized in P0. On z^k apply the diagonal
# multiplier 1/(d+k)!, interpreted as 0 for negative factorial arguments.
# Its finite stability symbol is a homogeneous associated Laguerre
# polynomial even for d<0. Verify the precise two Laguerre identities.
z=sp.Symbol("z")
for N in range(12):
    for d in range(-N,12):
        sym=sum(sp.Rational(C(N,k),fac(d+k))*z**k for k in range(max(0,-d),N+1))
        if d>=0:
            alt=sp.Rational(fac(N),fac(N+d))*sp.assoc_laguerre(N,d,-z)
        else:
            alt=z**(-d)*sp.assoc_laguerre(N+d,-d,-z)
        assert sp.expand(sym-alt)==0,(N,d,sym,alt)
for N in range(11):
    for m in range(11):
        # Polynomial times m!, i.e. matching counts by size.
        b=min(m,N);a=max(m,N)
        f=sum(C(N,i)*C(m,i)*fac(i)*z**i for i in range(b+1))
        g=fac(b)*z**b*sp.assoc_laguerre(b,a-b,-1/z)
        assert sp.cancel(f-g)==0
print("Exact Laguerre symbol identities verified in both signs of d, and matching-factor identities verified.")

@lru_cache(None)
def lifted(R,h0,h2):
    a,b,c=R;m=a+c-h0;n=h2;d=c-m-n
    row=[0]*(a+b+1)
    if min(m,n)<0:return tuple(row)
    for i in range(min(m,a)+1):
        for j in range(min(n,b)+1):
            k=i+j
            if d+k<0:continue
            u=C(a,i)*C(b,j)*C(c,m-i)*C(c-m+i,n-j)
            for v in range(k+1):row[a-i+v]+=u*C(k,v)
    return tuple(row)

@lru_cache(None)
def realroot(f):
    if len(f)<=2:return True
    if len(f)==3:return f[1]**2>=4*f[0]*f[2]
    base=sp.Poly.from_list(list(reversed(f)),gens=z)
    return sum(mult*g.count_roots(-sp.oo,0) for g,mult in base.sqf_list()[1])==base.degree()
def primitive(f):
    lo=next(i for i,v in enumerate(f) if v)
    hi=max(i for i,v in enumerate(f) if v)
    g=gcd(*f[lo:hi+1])
    return tuple(v//g for v in f[lo:hi+1])

V=sp.symbols('a0 a1 a2 x0 x1 x2')
@lru_cache(None)
def pto(e):
    i,j=e
    if j-i in (1,8):return sp.Integer(1)
    if e in seed:return V[seed.index(e)]
    k,l=next(f for f in seed if cross(e,f))
    def P(a,b):return pto(edge(a,b))
    return sp.cancel((P(i,k)*P(j,l)+P(i,l)*P(j,k))/P(k,l))
rad=48;unit=[rad**i for i in range(6)]
@lru_cache(None)
def terms(e):
    n,d=sp.fraction(pto(e))
    assert d==sp.prod(v for v,f in zip(V,seed) if cross(e,f))
    return [(sum(x*y for x,y in zip(u,unit)),int(c)) for u,c in sp.Poly(n,*V).terms()]
def direct(s,p):
    assert 2*sum(p)+2<rad
    M={0:1}
    for e,m in zip(s,p):
        for _ in range(m):
            P=defaultdict(int)
            for x,y in M.items():
                for v,c in terms(e):P[x+v]+=y*c
            M=P
    return M

stats=Counter();cases=0; example=None
for size in range(3,7):
    for s in combinations(D,size):
        if any(cross(e,f) for e,f in combinations(s,2)):continue
        if {walk[e][0] for e in s if e in walk}!={0,1,2}:continue
        orbit={rot(s,k) for k in range(3)}
        if min(orbit)!=s:continue
        p=tuple(1+(2*i+1)%3 for i in range(size))
        if sum(p)<9:p=(p[0]+9-sum(p),*p[1:])
        js=[j for j in range(3) if (lambda k:k[0]==k[2]=='F' and k[1]!='L')(config(s,p,j)[4])]
        if not js:continue
        P=direct(s,p)
        for j in js:
            cases+=len(orbit)
            sh,N,Z,W,K=config(s,p,j);hunit=unit[j+3]
            roots={v-v//hunit%rad*hunit for v in P}
            for root in roots:
                a=tuple(root//w%rad for w in unit)
                A=[a[(sh+i)%3] for i in range(3)]
                h=[a[3+(sh+i)%3] for i in range(3)]
                k1=A[1]-N[1]-h[0]+h[2]
                R=N[:];scalar=1
                if K[1]=='R':
                    scalar=C(Z[0],k1);R[0]-=k1
                if K[1]=='N':scalar=C(W[1],k1)
                assert scalar and min(R)>=0
                pure=lifted(tuple(R),h[0],h[2]);actual=[]
                for q in range(N[0]+N[1]+1):
                    h[1]=q
                    mul=scalar
                    for i in range(3):
                        if K[i]!='F':continue
                        k=A[i]-N[i]-h[i-1]+h[(i+1)%3]
                        mul*=C(W[i]+N[i]+N[i-1]-h[i],k)
                    actual.append(mul*(pure[q] if q<len(pure) else 0))
                assert actual==[P.get(root+q*hunit,0) for q in range(len(actual))]
                f=primitive(actual)
                assert realroot(f),(s,p,j,A,h,f)
                stats["whole Ptolemy rows"]+=1
                stats["positive-endpoint triples"]+=max(0,len(f)-2)
                if R[0]+h[2]<h[0]:
                    stats["old D1 negative, rows"]+=1
                    stats["old D1 negative, triples"]+=max(0,len(f)-2)
                    if len(f)>=3 and example is None:
                        den=tuple(sum(v for e,v in zip(s,p) if cross(e,g)) for g in seed)
                        lo=next(q for q,v in enumerate(actual) if v)
                        ex=root+(lo+1)*hunit
                        example=(s,p,seed[j+3],tuple(ex//w%rad-d for w,d in zip(unit,den)),
                                 tuple(actual[lo:lo+3]),R[0]+h[2]-h[0])
print("Two-full-neighbor directions (orbit-weighted):",cases,"independent exact results:",dict(stats))
print("Primitive rows tested exactly:",realroot.cache_info())
print("Previously uncovered example: support,powers,direction,center,triple,D1:",example)
```
