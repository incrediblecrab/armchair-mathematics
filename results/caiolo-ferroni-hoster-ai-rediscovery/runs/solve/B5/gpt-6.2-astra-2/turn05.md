```python
import numpy as np, math, random
from functools import lru_cache
from math import comb
# Operations on lower-flat type counts. Cone(a,q,P) adds a projective
# vertex of dimension a-1 over F_q and takes all lifts of the base points.
# Flats are specified by intersection with the vertex, image flat, and a
# linear map from the image to the vertex modulo that intersection.
@lru_cache(None)
def gb(n,k,q):
 return math.prod(q**(n-i)-1 for i in range(k))//math.prod(q**(k-i)-1 for i in range(k))
def U(r,n):
 return list(range(r+1)),np.array([[int(i==j) if i>=j else comb(n if j==r else j,i) for i in range(r+1)] for j in range(r+1)],object)
def PG(r,q,aff=False):
 return list(range(r+1)),np.array([[0 if i>j else 1 if i==0 else (q**(j-i)*gb(j-1,i-1,q) if aff else gb(j,i,q)) for i in range(r+1)] for j in range(r+1)],object)
def join(P,Q,q=1):
 a,A=P;b,B=Q
 z=np.kron(A,B)
 if q>1:
  for i,t in enumerate(a):
   for j,s in enumerate(a[:i]):
    z[i*len(b):(i+1)*len(b),j*len(b):(j+1)*len(b)]*=np.array([q**((t-s)*v) for v in b],object)
 return [u+v for u in a for v in b],z
def trunc(P,r):
 a,A=P
 if r==a[-1]:return P
 ix=[i for i in range(len(a)) if a[i]<r]+[len(a)-1]
 return [a[i] for i in ix[:-1]]+[r],A[np.ix_(ix,ix)]
def H(P):
 a,Z=P; b=[];h=[]
 for j,d in enumerate(a):
  ix=np.flatnonzero(Z[j,:j])
  row=np.zeros(len(a),object);row[j]=1
  for i in ix:row-=Z[j,i]*b[i]
  b.append(row)
  v=[abs(row[0])]+[0]*max(0,(d-1)//2)
  for i in ix:
   gap=d-a[i];u=abs(row[i])
   if not u or gap<=1:continue
   s=0;f=h[i]
   for k in range(1,len(v)):
    if k<=len(f):s+=f[k-1]
    if 0<=k-gap<len(f):s-=f[k-gap]
    v[k]+=s*u
  h.append(v+(v[-2::-1] if d%2 else v[::-1]) if d else [1])
 return h[-1]
def gamma(h):
 d=len(h)-1;g=[]
 for k in range(d//2+1):
  g.append(h[k]-sum(c*comb(d-2*i,k-i) for i,c in enumerate(g)))
 return g
random.seed(628)
smallest=(1,None);ct=0
for it in range(2800):
 q=random.choice([2,3,7,31,257,65537])
 def base(s):
  t=random.randrange(3)
  if t==0:
   n=random.choice([s,s+1,max(s,q-1),max(s,int(q**.5))])
   return U(s,n),('U',s,n)
  return PG(s,q,t==1),('AG' if t==1 else 'PG',s,q)
 P,tag=base(random.randint(1,7))
 for j in range(random.randint(1,4)):
  a=random.randint(1,6)
  if (a+1)*len(P[0])>175:break
  if random.random()<.67:
   P=join(PG(a,q),P,q);tag=('cone',a,q,tag)
  else:
   Q,tg=base(a);P=join(P,Q);tag=(tag,'+',tg)
  if random.random()<.52:
   r=random.randint(min(5,P[0][-1]),P[0][-1])
   P=trunc(P,r);tag=('trunc',r,tag)
 if P[0][-1]<5:continue
 h=H(P);g=gamma(h);ct+=1
 roots=np.roots([x/g[0] for x in g[::-1]])
 if max(abs(x.imag)/max(abs(x),1e-100) for x in roots)>1e-7:
  print("CANDIDATE",tag,h,g,roots);break
 roots=np.sort(roots.real)
 gap=min((roots[1:]-roots[:-1])/abs(roots[:-1]))
 if gap<smallest[0]:smallest=(gap,(tag,roots))
else:print("No hit in",ct,"cone/sum/truncation examples. Closest relative gap:",smallest)
```


