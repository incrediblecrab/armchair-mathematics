```python
import itertools, math, random, numpy as np
from math import comb
from functools import lru_cache

@lru_cache(None)
def gb(n,k,q):
 if k<0 or k>n:return 0
 return math.prod(q**(n-i)-1 for i in range(k))//math.prod(q**(k-i)-1 for i in range(k))

def flaggeom(ds,q):
 T=list(itertools.product(*[range(d+1) for d in ds]))
 def num(a,b):
  v=1;diff=0
  for x,y in zip(a,b):
   if x<y:return 0
   v*=gb(x,y,q)*q**(diff*y);diff+=x-y
  return v
 return [sum(t) for t in T],np.array([[num(a,b) for b in T] for a in T],object)
def project(P,k,contract):
 r,Z=P;n=len(r);span=[bool(z) for z in Z[:,k]]
 # A flat G of the old matroid not spanning A permits a flat G+p
 # exactly when no cover of G spans A. Such flats survive contraction.
 near=np.zeros(n,bool)
 for i in range(n):
  if span[i]:
   for j in np.flatnonzero(Z[i,:i]):
    if r[j]+1==r[i]:near[j]=True
 T=[(i,t) for i in range(n) for t in (0,1)
    if (t and (span[i] or not near[i])) or (not t and not span[i] and not contract)]
 I,t=np.array(T).T
 return [r[i]+int(t and not span[i])-int(contract) for i,t in T],Z[np.ix_(I,I)]*(t[:,None]>=t[None,:])
def gam(P):
 a,Z=P;n=len(a);B=np.eye(n,dtype=object);h=[]
 for j,d in enumerate(a):
  ix=np.flatnonzero(Z[j,:j])
  if len(ix):B[j,:j]=-Z[j,ix]@B[ix,:j]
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
random.seed(199);ct=0;best=(1,None)
for it in range(1900):
 ds=[random.randint(1,5) for j in range(random.randint(2,3))]
 if sum(ds)<5 or math.prod(d+1 for d in ds)>125:continue
 q=random.choice([2,5,31,257,4099,65537])
 P=flaggeom(ds,q);tag=[ds,q]
 for t in range(random.randint(1,8)):
  r,Z=P
  if len(r)>165:break
  anchors=[i for i in range(len(r)) if r[i]>=2 and Z[-1,i]==1]
  if not anchors:break
  k=random.choice(anchors);contract=r[-1]>5 and random.random()<.64
  P=project(P,k,contract);tag.append((k,contract))
 g=gam(P);ct+=1
 z=np.roots([c/g[0] for c in g[::-1]])
 if any(abs(x.imag)>1e-6*max(1e-30,abs(x)) for x in z):
  print("Candidate for exact checking:",tag,g,z,flush=True);break
 z=np.sort(z.real);gap=min(np.diff(z)/abs(z[:-1]))
 if gap<best[0]:best=(gap,(tag,z))
else:print("No hit among",ct,"principal extensions/truncations of projective flags; closest:",best)
```
