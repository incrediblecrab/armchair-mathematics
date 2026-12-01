```python
import numpy as np, random, math
from math import comb
from functools import lru_cache

# Pointed matroids. Flat states: 0 avoids p, 1 has p as a coloop
# of the restriction, 2 spans p after removing p. Parallel connection
# glues two copies of p; deleting the glued point gives a 2-sum
# when p is nondegenerate. Fields on the two sides can be different.
@lru_cache(None)
def gb(n,k,q):
 if k<0 or k>n:return 0
 if q==1:return comb(n,k)
 return math.prod(q**(n-i)-1 for i in range(k))//math.prod(q**(k-i)-1 for i in range(k))
def geo(r,q):
 types=[(0,0)]+[(j,t) for j in range(1,r+1) for t in (0,1) if t or j<r]
 def count(j,t,i,u):
  if i>j or u>t:return 0
  if t:return gb(j-1,i-1,q) if u else gb(j,i,q)-gb(j-1,i-1,q)
  return gb(j,i,q)
 return ([j for j,t in types],[0 if not t else 1 if q==1 or j==1 else 2 for j,t in types],
         np.array([[count(j,t,i,u) for i,u in types] for j,t in types],object))
def par(P,Q):
 a,s,A=P;b,t,B=Q
 ij=[(i,j) for i in range(len(a)) for j in range(len(b)) if bool(s[i])==bool(t[j])]
 i,j=np.array(ij).T
 return ([a[k]+b[l]-bool(s[k]) for k,l in ij],[max(s[k],t[l]) for k,l in ij],
         A[np.ix_(i,i)]*B[np.ix_(j,j)])
def delete(P):
 a,s,A=P;ix=[i for i in range(len(a)) if s[i]!=1]
 # If a type-1 top (p a global coloop) is removed, there is a
 # unique surviving top. We use this only for non-coloops.
 assert s[-1]==2
 return [a[i] for i in ix],A[np.ix_(ix,ix)]
def freepoint(P):
 a,A=P;n=len(a);r=a[-1]
 ij=[(i,t) for t in (0,1) for i in range(n) if a[i]+t<r]+[(n-1,1)]
 u,v=np.array(ij).T
 return [a[i]+t if k<len(ij)-1 else r for k,(i,t) in enumerate(ij)],list(v[:-1])+[2],A[np.ix_(u,u)]*(v[:,None]>=v[None,:])
def trunc(P,r):
 a,s,A=P
 if r==a[-1]:return P
 ix=[i for i,v in enumerate(a) if v<r]+[len(a)-1]
 return [a[i] for i in ix[:-1]]+[r],[s[i] for i in ix[:-1]]+[2],A[np.ix_(ix,ix)]
def gam(P):
 a,A=P;n=len(a);B=np.eye(n,dtype=object);h=[]
 for j,d in enumerate(a):
  ix=np.flatnonzero(A[j,:j])
  if len(ix):B[j,:j]=-A[j,ix]@B[ix,:j]
  v=[abs(B[j,0])]+[0]*max(0,(d-1)//2)
  for i in ix:
   gap=d-a[i];u=abs(B[j,i])
   if not u or gap<2:continue
   f=h[i];s=0
   for k in range(1,len(v)):
    if k<=len(f):s+=f[k-1]
    if 0<=k-gap<len(f):s-=f[k-gap]
    v[k]+=s*u
  h.append(v+(v[-2::-1] if d%2 else v[::-1]) if d else [1])
 f=h[-1];d=len(f)-1;g=[]
 for k in range(d//2+1):g.append(f[k]-sum(c*comb(d-2*i,k-i) for i,c in enumerate(g)))
 return g
random.seed(9136);ct=0;best=(1,None)
def make():
 r=random.randint(2,7);q=random.choice([2,3,7,31,257,65537])
 return geo(r,q),(r,q)
for it in range(3200):
 P,tag=make()
 for step in range(random.randint(1,4)):
  Q,tg=make()
  if len(P[0])*len(Q[0])>400:break
  P=par(P,Q);tag=('par',tag,tg)
  if random.random()<.48:
   r=random.randint(min(5,P[0][-1]),P[0][-1]);P=trunc(P,r);tag=('trunc',r,tag)
  if random.random()<.38 and len(P[0])<130:
   P=freepoint(delete(P));tag=('freepoint-after-delete',tag)
 if P[0][-1]<5:continue
 for delete_p in (False,True):
  g=gam(delete(P) if delete_p else (P[0],P[2]));ct+=1
  z=np.roots([c/g[0] for c in g[::-1]])
  if any(abs(x.imag)>1e-6*max(1e-30,abs(x)) for x in z):
   print("Candidate",tag,delete_p,g,z,flush=True);raise SystemExit
  z=np.sort(z.real);gap=min(np.diff(z)/abs(z[:-1]))
  if gap<best[0]:best=(gap,(tag,delete_p,z))
print("No hit among",ct,"point-gluing examples; closest pair:",best)
```
