```python
import math, random, numpy as np
from math import comb
from functools import lru_cache

# Elongation by k is matroid union with a rank-k uniform matroid:
# rk'(S)=min(|S|,rk(S)+k). A set of old nullity <k is a new flat;
# at nullity >=k, it is a new flat exactly when it was an old flat.
def inv(Z):
 n=len(Z);B=np.eye(n,dtype=object)
 for j in range(1,n):
  ix=np.flatnonzero(Z[j,:j])
  if len(ix):B[j,:j]=-Z[j,ix]@B[ix,:j]
 return B
def elong(P,k):
 a,n,Z=P; R=min(n[-1],a[-1]+k)
 if R==n[-1]:return U(R,R)
 if k==0:return P
 B=inv(Z);big=[i for i in range(len(a)) if n[i]-a[i]>k]
 # For each old flat, W[i,s] counts spanning subsets of size s.
 C=np.array([[comb(v,s) if v>=s else 0 for s in range(R)] for v in n],object)
 W=B@C
 for i in range(len(n)):
  for s in range(R):
   if s-a[i]>=k:
    W[i,s]=int(s==n[i] and s-a[i]==k)
 counts=Z[big]@W
 sizes=[s for s in range(R) if counts[-1,s]]
 N=len(sizes);A=np.zeros((N+len(big),N+len(big)),object)
 for j,v in enumerate(sizes):
  for i,s in enumerate(sizes[:j+1]):A[j,i]=comb(v,s)
 A[N:,:N]=counts[:,sizes];A[N:,N:]=Z[np.ix_(big,big)]
 return sizes+[a[i]+k for i in big],sizes+[n[i] for i in big],A
def U(r,n):
 return list(range(r+1)),list(range(r))+[n],np.array([[int(i==j) if i>=j else comb(n if j==r else j,i) for i in range(r+1)] for j in range(r+1)],object)
@lru_cache(None)
def gb(n,k,q):
 return math.prod(q**(n-i)-1 for i in range(k))//math.prod(q**(k-i)-1 for i in range(k))
def PG(r,q,aff=False):
 n=[0]+[(q**(i-1) if aff else (q**i-1)//(q-1)) for i in range(1,r+1)]
 return list(range(r+1)),n,np.array([[0 if i>j else 1 if i==0 else (q**(j-i)*gb(j-1,i-1,q) if aff else gb(j,i,q)) for i in range(r+1)] for j in range(r+1)],object)
def join(P,Q):
 a,n,A=P;b,m,B=Q
 return [u+v for u in a for v in b],[u+v for u in n for v in m],np.kron(A,B)
def trunc(P,r):
 a,n,A=P
 if r==a[-1]:return P
 ix=[i for i in range(len(a)) if a[i]<r]+[len(a)-1]
 return [a[i] for i in ix[:-1]]+[r],[n[i] for i in ix],A[np.ix_(ix,ix)]
def gamma(P):
 a,n,Z=P; B=inv(Z); h=[]
 for j,d in enumerate(a):
  v=[abs(B[j,0])]+[0]*max(0,(d-1)//2)
  for i in np.flatnonzero(B[j,:j]):
   gap=d-a[i];u=abs(B[j,i])
   if gap<=1:continue
   s=0;f=h[i]
   for k in range(1,len(v)):
    if k<=len(f):s+=f[k-1]
    if 0<=k-gap<len(f):s-=f[k-gap]
    v[k]+=s*u
  h.append(v+(v[-2::-1] if d%2 else v[::-1]) if d else [1])
 f=h[-1];d=len(f)-1;g=[]
 for k in range(d//2+1):
  g.append(f[k]-sum(c*comb(d-2*i,k-i) for i,c in enumerate(g)))
 return g
random.seed(6023)
def base(s):
 t=random.randrange(3)
 if t==0:
  n=s+random.choice([0,5,50,10000]);return U(s,n),('U',s,n)
 q=random.choice([2,5,31,257])
 return PG(s,q,t==1),('AG' if t==1 else 'PG',s,q)
ct=0;smallest=(1,None)
for it in range(2400):
 P,tag=base(random.randint(2,8))
 for j in range(random.randint(1,4)):
  s=random.randint(1,6)
  if (s+1)*len(P[0])<110 and random.random()<.57:
   Q,tg=base(s);P=join(P,Q);tag=(tag,'+',tg)
  if random.random()<.65:
   k=random.randint(1,5);P=elong(P,k);tag=('elong',k,tag)
  if random.random()<.52:
   r=random.randint(min(5,P[0][-1]),P[0][-1]);P=trunc(P,r);tag=('trunc',r,tag)
 if P[0][-1]<5:continue
 g=gamma(P);ct+=1;z=np.roots([x/g[0] for x in g[::-1]])
 if any(abs(x.imag)>1e-6*max(1e-20,abs(x)) for x in z):
  print("CANDIDATE",tag,g,z,flush=True);break
 z=np.sort(z.real);gap=min(np.diff(z)/abs(z[:-1]))
 if gap<smallest[0]:smallest=(gap,(tag,z))
else:print("No hit among",ct,"elongation/truncation examples. Smallest gap:",smallest)
```
