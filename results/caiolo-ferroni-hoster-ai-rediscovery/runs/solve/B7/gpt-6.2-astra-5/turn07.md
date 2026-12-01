```python
# Mix two field sizes in the same ambient space: take all points at infinity
# over F_Q and the affine points of an s-dimensional F_q-subspace (q |field Q).
# A nonempty affine d-flat has k-dimensional rational direction intersection;
# its restriction is a smaller instance of the same family. Count directions
# with a given intersection by subspace-lattice Mobius inversion.
from functools import lru_cache
from math import comb
import sympy as sp, numpy as np, time
C=lru_cache(None)
@C
def gb(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
@C
def sub(a,s,d,k,q,Q):
    return gb(s,k,q)*sum((-1)**i*q**(i*(i-1)//2)*gb(s-k,i,q)*gb(a-k-i,d-k-i,Q)
                         for i in range(min(s,d)-k+1))
@C
def fh(r,s,q,Q):
    # s=-1 means the full projective geometry. Otherwise 0<=s<=r-1.
    if r==0:return (1,),(1,)
    f=[0]*(r+1);h=[0]*r
    for j in range(r):
        if s<0:terms=[(gb(r,j,Q),-1)]
        else:
            terms=[(gb(r-1,j,Q),-1)]
            if j:
                terms += [(q**(s-k)*sub(r-1,s,j-1,k,q,Q),k) for k in range(min(s,j-1)+1)]
        v=[0]*(j+1)
        for n,k in terms:
            assert n>=0
            if n:
                for i,c in enumerate(fh(j,k,q,Q)[0]):v[i]+=n*c
        sign=(-1)**(r-j+1)
        for i,c in enumerate(v):
            for l in range(i,i+r-j):h[l]+=sign*c;f[l]+=sign*c
            f[i+r-j]+=sign*c
    return tuple(f),tuple(h)
def gamma(h):
    d=len(h)-1;g=[]
    assert h==h[::-1]
    for j in range(d//2+1):g.append(h[j]-sum(a*comb(d-2*i,j-i) for i,a in enumerate(g)))
    return g
def check(g):
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    # Scale the variable as well as the ordinate to limit loss of precision.
    g1,g0=g[1],g[0];d=len(g)-1
    a=[v*g0**i*g1**(d-i) for i,v in enumerate(g)]
    roots=np.roots([b/max(a) for b in a[::-1]])
    if all(z.imag==0 and z.real<0 for z in roots):
        z=sorted(float(-v.real) for v in roots)
        for i,(l,r) in enumerate(zip(z,z[1:]),1):
            p,q=((l+r)/2).as_integer_ratio();v=a[-1];den=1
            for b in a[-2::-1]:den*=q;v=b*den-p*v
            if (-1)**i*v<=0:break
        else:return True
    poly=sp.Poly.from_list(g[::-1],sp.Symbol("x"))
    return all(t.count_roots(-sp.oo,0)==t.degree() for t,k in poly.sqf_list()[1])
count=0;start=time.monotonic()
for r in range(5,20):
    for q in (2,3,7,31):
        for e in (1,2,3,5,11):
            Q=q**e
            for s in range(r):
                h=fh(r,s,q,Q)[1];g=gamma(h);count+=1
                if not check(g):
                    print("EXACT FAILURE: rank,s,q,Q =",r,s,q,Q,"H =",h,"gamma =",g);raise SystemExit
            assert e!=1 or fh(r,r-1,q,Q)==fh(r,-1,q,Q)
    if time.monotonic()-start>120:break
print("Exactly checked",count,"two-field hyperplane/affine configurations through rank",r)
```
