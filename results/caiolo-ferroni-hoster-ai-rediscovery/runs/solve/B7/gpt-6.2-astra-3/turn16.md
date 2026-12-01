```python
from math import comb, isqrt
from functools import lru_cache as memo

# Duals of paving matroids. A primal hyperplane of size n-s induces
# the split |B intersect S| <= s-1 in the dual, S its complement.
# The single-split matroid is a truncation of U_(s-1,s) + Boolean_(n-s).
def fh(lo,r):
    a=[0]*(r+1);b=[0]*r
    for j,c,p in lo:
        d=r-j;s=c*(-1)**(d+1)
        for k,t in enumerate(p):
            v=s*t;a[k]+=v
            if k+d+1<=r:a[k+d+1]-=v
            b[k]+=v
            if k+d<r:b[k+d]-=v
    for k in range(1,r+1):a[k]+=a[k-1]
    for k in range(1,r):b[k]+=b[k-1]
    return a,b
@memo(None)
def boolean(n):
    return fh([(j,comb(n,j),boolean(j)) for j in range(n)],n)[0] if n else (1,)
@memo(None)
def uniform(n,r):return fh([(j,comb(n,j),boolean(j)) for j in range(r)],r)[1]
@memo(None)
def split(s,m,r):
    lo=[]
    for j in range(r):
        total=comb(s+m,j)
        if j>=s-1:
            total-=sum(comb(s,k)*comb(m,j-k) for k in range(max(s-1,j-m),min(j,s)+1))
            i=j-(s-1)
            if i<=m:lo.append((j,comb(m,i),split(s,i,j)[0]))
        lo.append((j,total,boolean(j)))
    return fh(lo,r)
def gamma(h):
 d=len(h)-1;g=[]
 for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
 return g
def real(g):
 d=len(g)-1;pn=0;pd=1
 for i in range(1,d):
    L=1<<max(16,16+(g[i+1].bit_length()-g[i-1].bit_length()+1)//2)
    a=isqrt(g[i-1]*L*L//g[i+1])
    if a*pd<=pn*L or sum(t*(-a)**j*L**(d-j) for j,t in enumerate(g))*(-1)**i<=0:break
    pn,pd=a,L
 else:return True
 import sympy as sp
 P=sp.Poly.from_list(g[::-1],sp.Symbol('x'));return sum(m*p.count_roots(-sp.oo,0) for p,m in P.sqf_list()[1])==d
def test(n,d,h,z):
    r=n-d;s=n-h
    p=uniform(n,r);q=split(s,h,r)[1]
    g=gamma([u+z*(v-u) for u,v in zip(p,q)])
    return real(g)
cnt=0
# Hyperplanes are affine lines, projective lines, or planes of S(3,q+1,q^2+1).
for n,d,h,z in [(q*q,3,q,q*(q+1)) for q in (3,4,5,7)]+[(q*q+q+1,3,q+1,q*q+q+1) for q in (2,3,4,5,7)]+[(q*q+1,4,q+1,q*(q*q+1)) for q in (3,4,5,7)]+[(24,6,8,759),(12,6,6,132)]:
 if n-d<5:continue
 for m in set([1,z//4,z//2,3*z//4,z]):
    assert test(n,d,h,m),(n,d,h,m)
    cnt+=1
print("exact duals of design paving matroids and partial designs:",cnt)
```
