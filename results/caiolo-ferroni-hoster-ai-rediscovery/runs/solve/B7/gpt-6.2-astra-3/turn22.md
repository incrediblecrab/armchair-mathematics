```python
from math import comb, prod, factorial, isqrt
from functools import lru_cache as memo

# Search matroid duals of parallel extensions of projective geometries.
# A flat of the dual is the complement of a cyclic set of the original.
@memo(None)
def Q(b,j,q):
    if not 0<=j<=b:return 0
    if j in (0,b):return 1
    if q==1:return comb(b,j)
    return prod(q**(b-i)-1 for i in range(j))//prod(q**(j-i)-1 for i in range(j))
@memo(None)
def cyc(b,q,t):
    n=t*Q(b,1,q)
    counts=[comb(n,s) for s in range(n+1)]
    # enumerate by rank j of cyclic core, then add a rank-k independent
    # subset in the contraction (these k elements are exactly the coloops)
    for j in range(b):
        mult=Q(b,j,q);basis=1
        for k in range(b-j+1):
            if k:basis=basis*(t*(Q(b,1,q)-Q(j+k-1,1,q)))//k
            for s,c in enumerate(cyc(j,q,t)):
                if c:counts[s+k]-=mult*basis*c
    assert min(counts)>=0
    return tuple(counts)
@memo(None)
def fh(b,q,t,l,r):
    # dual of (t-fold PG(b-1,q) plus l loops), truncated to r
    if not r:return ((1,),(1,))
    f=[0]*(r+1);h=[0]*r;n=t*Q(b,1,q)+l
    for j in range(b+1):
        m=t*Q(j,1,q);N=Q(b,j,q)
        for s,c in enumerate(cyc(j,q,t)):
            if not c:continue
            for a in range(max(0,n-b+j-s-r+1),l+1):
                k=n-b+j-s-a
                d=r-k
                z=c*N*comb(l,a)*(-1)**(d+1)
                for i,u in enumerate(fh(b-j,q,t*q**j,m-s+l-a,k)[0]):
                    v=z*u;f[i]+=v;h[i]+=v
                    if i+d+1<=r:f[i+d+1]-=v
                    if i+d<r:h[i+d]-=v
    for i in range(1,r+1):f[i]+=f[i-1]
    for i in range(1,r):h[i]+=h[i-1]
    assert h==h[::-1]
    return tuple(f),tuple(h)
def rr(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    m=len(g)-1;pn,pd=0,1
    for i in range(1,m):
        L=1<<max(16,16+(g[i+1].bit_length()-g[i-1].bit_length()+1)//2)
        a=isqrt(g[i-1]*L*L//g[i+1])
        if a*pd<=pn*L or sum(b*(-a)**j*L**(m-j) for j,b in enumerate(g))*(-1)**i<=0:break
        pn,pd=a,L
    else:return True
    import sympy as sp
    p=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
    return sum(k*v.count_roots(-sp.oo,0) for v,k in p.sqf_list()[1])==m
cnt=0
for b in range(2,8):
 for q in (1,2,3,4,5,7):
  for t in (1,2,3,5,8,13):
   n=t*Q(b,1,q);R=n-b
   if not 5<=R<=110:continue
   for r in sorted(set([5,(5+R)//2,R,max(5,R-3)])):
    h=fh(b,q,t,0,r)[1]
    if not rr(h):print("dual geometry failure",b,q,t,r,h);raise SystemExit
    cnt+=1
   fh.cache_clear()
print("exact dual-geometry and truncation tests",cnt)
```
