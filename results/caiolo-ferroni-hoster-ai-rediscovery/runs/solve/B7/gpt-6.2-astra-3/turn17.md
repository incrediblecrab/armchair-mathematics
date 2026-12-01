```python
from math import comb,prod,isqrt
from functools import lru_cache as memo
@memo(None)
def Q(n,k,q):
 if not 0<=k<=n:return 0
 if k==0 or k==n:return 1
 if q==1:return comb(n,k)
 return prod(q**(n-i)-1 for i in range(k))//prod(q**(k-i)-1 for i in range(k))
def fh(lo,r):
 f=[0]*(r+1);h=[0]*r
 for j,c,p in lo:
  d=r-j;m=c*(-1)**(d+1)
  for k,x in enumerate(p):
   z=x*m;f[k]+=z;h[k]+=z
   if k+d+1<=r:f[k+d+1]-=z
   if k+d<r:h[k+d]-=z
 for k in range(1,r+1):f[k]+=f[k-1]
 for k in range(1,r):h[k]+=h[k-1]
 return f,h
@memo(None)
def geom(n,q,r):
 if not r:return ([1],[1])
 return fh([(j,Q(n,j,q),geom(j,q,j)[0]) for j in range(r)],r)
@memo(None)
def split(s,l,k,q,r):
 lo=[]
 for j in range(min(l,r-1)+1):
  A=Q(l,j,q)
  for i in range(min(k,r-j)):
   v=i+j
   lo.append((v,A*Q(s,i,q)*q**((s-i)*j),geom(v,q,v)[0]))
  if k+j<r:
   lo.append((k+j,A,split(s,j,k,q,k+j)[0]))
 return fh(lo,r)
def real(h):
 d=len(h)-1;g=[]
 for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
 if min(g)<=0:return False
 d=len(g)-1;pn=0;pd=1
 for i in range(1,d):
    L=1<<max(16,16+(g[i+1].bit_length()-g[i-1].bit_length()+1)//2)
    a=isqrt(g[i-1]*L*L//g[i+1])
    if a*pd<=pn*L or sum(t*(-a)**j*L**(d-j) for j,t in enumerate(g))*(-1)**i<=0:break
    pn,pd=a,L
 else:return True
 import sympy as sp
 P=sp.Poly.from_list(g[::-1],sp.Symbol('x'));return sum(m*p.count_roots(-sp.oo,0) for p,m in P.sqf_list()[1])==d
cnt=0
for r in range(5,16):
 for k in range((r+1)//2,r):
  for s in set([k+1,r,2*r]):
   for l in set([s,2*s,max(r-k,3)]):
    for q in (2,7,127):
     A=geom(s+l,q,r)[1]
     B=split(s,l,k,q,r)[1]
     t=2*k-r
     e=max(s,l)*(min(s,l)-(s-t)+1)
     m=q**max(0,e)
     for b in set([1,m,max(1,m//2)]):
      h=[u+b*(v-u) for u,v in zip(A,B)];cnt+=1
      if not real(h):
       print("q-split candidate",s,l,k,q,r,b);raise SystemExit
print("exact q-split parameter tests",cnt)
```
