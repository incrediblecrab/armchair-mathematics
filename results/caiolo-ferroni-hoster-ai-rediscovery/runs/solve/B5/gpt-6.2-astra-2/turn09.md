```python
import random, math, numpy as np
from math import comb
from functools import lru_cache

@lru_cache(None)
def gb(n,k,q):
 if k<0 or k>n:return 0
 if q==1:return comb(n,k)
 return math.prod(q**(n-i)-1 for i in range(k))//math.prod(q**(k-i)-1 for i in range(k))
def base(r,q,aff=False):
 a=list(range(r+1))
 # Counts ABOVE a specified flat, including above the empty flat.
 return a,np.array([[0 if j<i else (q**(r-j)*gb(r-1,j-1,q) if aff and i==0 and j else gb(r-i,j-i,q)) for j in a] for i in a],object)
def U(r,n):
 a=list(range(r+1))
 return a,np.array([[0 if j<i else 1 if j==r else comb(n-i,j-i) for j in a] for i in a],object)

# Vertex P is any restriction in an ambient v-space, not necessarily
# spanning. Retain all lifts outside the vertex of each point of Q.
# Counts above any vertex flat depend on its ambient dimension only
# once the next flat leaves the vertex. Thus upper type counts suffice.
def cone(P,Q,v,q):
 a,A=P;b,B=Q;na=len(a)
 T=[(d,i) for i in range(1,len(b)) for d in range(v+1)]
 D=np.zeros((na+len(T),na+len(T)),object);D[:na,:na]=A
 for j,(e,k) in enumerate(T,na):
  for i,d in enumerate(a):
   if e>=d:D[i,j]=gb(v-d,e-d,q)*B[0,k]*q**((v-e)*b[k])
  for i,(d,l) in enumerate(T[:j-na+1],na):
   if e>=d and B[l,k]:D[i,j]=gb(v-d,e-d,q)*B[l,k]*q**((v-e)*(b[k]-b[l]))
 return a+[d+b[i] for d,i in T],D
def trunc(P,r):
 a,A=P
 if r==a[-1]:return P
 ix=[i for i in range(len(a)) if a[i]<r]+[len(a)-1]
 return [a[i] for i in ix[:-1]]+[r],A[np.ix_(ix,ix)]
def gam(P):
 a,Z=P;n=len(a);B=np.eye(n,dtype=object);h=[]
 # Row-vector chain recursion for H=|B| (I-K)^-1 evaluated
 # at bottom. Here B contains upper rather than lower aggregates.
 for j,d in enumerate(a):
  ix=np.flatnonzero(Z[:j,j])
  if len(ix):B[:j,j]=-B[:j,ix]@Z[ix,j]
  v=[abs(B[0,j])]+[0]*max(0,(d-1)//2)
  for i in ix:
   gap=d-a[i];u=abs(B[i,j])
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
random.seed(41098)
ct=0;best=(1,None)
def make(r,p,exp):
 v=random.choice([1,1,random.randint(1,exp),exp])
 q=p**v
 t=random.randint(0,3)
 if not r:return U(0,0),('empty',)
 if t==0:
  n=random.choice([r,r+1,max(r,q)])
  return U(r,n),('U',r,n)
 return base(r,q,t==1),('AG' if t==1 else 'PG',r,q)
for it in range(4200):
 p=random.choice([2,3,7,31]); exp=random.choice([2,4,6,9,12])
 r=random.randint(1,5)
 Q,tag=make(r,p,exp)
 for step in range(random.randint(1,4)):
  v=random.randint(1,7)
  if (v+1)*len(Q[0])>105:break
  w=random.choice([v,v,random.randint(0,v)])
  P,tg=make(w,p,exp)
  q=p**exp
  Q=cone(P,Q,v,q);tag=(tg,'cone',v,q,tag)
  if random.random()<.30 and Q[0][-1]>5:
   k=random.randint(5,Q[0][-1]);Q=trunc(Q,k);tag=('trunc',k,tag)
 if Q[0][-1]<5:continue
 g=gam(Q);ct+=1
 z=np.roots([c/g[0] for c in g[::-1]])
 if any(abs(x.imag)>1e-6*max(1e-30,abs(x)) for x in z):
  print("Candidate for exact checking:",tag,g,z,flush=True);break
 z=np.sort(z.real);gap=min(np.diff(z)/abs(z[:-1]))
 if gap<best[0]:best=(gap,(tag,z))
else:print("No hit among",ct,"general-vertex cone arrays; closest:",best)
```
