```python
import math, random, itertools, numpy as np
from functools import lru_cache
from math import comb
@lru_cache(None)
def gb(n,k,q):
 if k<0 or k>n:return 0
 return math.prod(q**(n-i)-1 for i in range(k))//math.prod(q**(k-i)-1 for i in range(k))
def gam(a,A):
 n=len(a);B=np.eye(n,dtype=object);h=[]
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
# Embed PG(v-1,q) as a vertex; retain points of a subspace of
# dimension w inside the vertex, and every lift of every base point.
# For flats meeting the complement, distinguish dim(U cap W) and
# dim(U/(U cap W)) for their vertex-intersection subspace U.
def cone(P,v,w,q):
 a,A=P
 T=[(i,j,k) for k in range(len(a)) for j in range(v-w+1) for i in range(w+1)
    if k or not j]
 i,j,k=np.array(T).T
 B=A[np.ix_(k,k)].copy()
 D={}
 for l,(x,y) in enumerate(zip(i,j)):
  x,y=int(x),int(y)
  if (x,y) not in D:
   D[x,y]=[gb(x,int(u),q)*gb(y,int(t),q)*q**((x-int(u))*int(t)+(x+y-int(u)-int(t))*a[m])
           if x>=u and y>=t else 0 for u,t,m in T]
  B[l,:]*=D[x,y]
 return [u+t+a[m] for u,t,m in T],B
def base(r,q,aff):
 a=list(range(r+1))
 A=np.array([[0 if i>j else 1 if not i else q**(j-i)*gb(j-1,i-1,q) if aff else gb(j,i,q) for i in a] for j in a],object)
 return a,A
def trunc(P,r):
 a,A=P;ix=[i for i in range(len(a)) if a[i]<r]+[len(a)-1]
 return [a[i] for i in ix[:-1]]+[r],A[np.ix_(ix,ix)]
random.seed(507355);ct=0;best=(1,None)
for it in range(3000):
 q=random.choice([2,4,7,31,257,4099,65537])
 r=random.randint(1,6);aff=random.randrange(2)
 P=base(r,q,aff);tag=[('base',r,q,aff)]
 for step in range(random.randint(1,5)):
  v=random.randint(1,7);w=random.choice([0,0,v,random.randrange(v)])
  if len(P[0])*(w+1)*(v-w+1)>205:break
  P=cone(P,v,w,q);tag.append(('cone',v,w))
  if random.random()<.30 and P[0][-1]>5:
   k=random.randint(5,P[0][-1]);P=trunc(P,k);tag.append(('trunc',k))
 if P[0][-1]<5:continue
 g=gam(*P);ct+=1
 z=np.roots([c/g[0] for c in g[::-1]])
 if any(abs(x.imag)>1e-6*max(1e-30,abs(x)) for x in z):
  print("CANDIDATE",tag,g,z,flush=True);break
 z=np.sort(z.real);gap=min(np.diff(z)/abs(z[:-1]))
 if gap<best[0]:best=(gap,(tag,z))
else:print("No hit among",ct,"partially punctured cone examples. Closest gap:",best)
```
