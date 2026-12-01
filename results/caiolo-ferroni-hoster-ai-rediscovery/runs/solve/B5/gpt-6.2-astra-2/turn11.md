```python
import math, random, numpy as np
from math import comb
from functools import lru_cache

# Take every point at infinity of AG(h,q), and an arbitrary nonempty
# configuration X of affine points. Every affine e-flat meeting X is
# spanned in the resulting matroid (all its directions are present).
# Count such flats by inclusion-exclusion on X, grouped by the rank
# of the affine span. The required signed subset counts are just the
# characteristic coefficients of X.
@lru_cache(None)
def gb(n,k,q):
 if k<0 or k>n:return 0
 return math.prod(q**(n-i)-1 for i in range(k))//math.prod(q**(k-i)-1 for i in range(k))
def mul(a,b):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return c
def whit(r,n,q,t):
 if t==0:return [(-1)**i*comb(n,i) for i in range(r)]+[(-1)**r*comb(n-1,r-1)]
 # AG(r-1,q): characteristic polynomial (z-1) times factors
 # (z-q^i) does NOT hold in general. Compute Mobius rank by rank.
 sizes=[1]+[q**(r-j)*gb(r-1,j-1,q) for j in range(1,r+1)]
 mu=[1]
 for k in range(1,r+1):
  mu.append(-1-sum(q**(k-j)*gb(k-1,j-1,q)*mu[j] for j in range(1,k)))
 return [x*y for x,y in zip(sizes,mu)]
def gam(h,q,w):
 n=h+1
 N=[0]+[sum(-w[i]*gb(n-i,j-i,q) for i in range(1,min(j,len(w)-1)+1)) for j in range(1,n+1)]
 assert N[-1]==1 and min(N[1:])>0
 # Augmented-polynomial sums for infinity flats (per flat), and
 # affine flats (total over the rank). Proposition 4.6, last jump.
 I=[[1]];A=[[0]]
 def plus(v,f,b,c):
  if not c:return
  for i,t in enumerate(f):
   for j in range(b+1):v[i+j]+=t*c
 for j in range(1,n+1):
  v=[0]*(j+1);u=v[:]
  for i in range(j):
   d=j-i;c=(-1)**(d+1)
   plus(v,I[i],d,c*gb(j,i,q))
   plus(u,I[i],d,c*N[j]*gb(j-1,i,q))
   if i:plus(u,A[i],d,c*gb(n-i,j-i,q))
  I.append(v);A.append(u)
 H=A[-1][:]
 for i in range(n):
  c=(-1)**(n-i)
  for j,t in enumerate(I[i]):H[j]+=t*c*gb(h,i,q)
  for j,t in enumerate(A[i]):H[j]+=t*c
 assert H[0]==0 and H[1:]==H[:0:-1]
 H=H[1:];g=[]
 for k in range(h//2+1):g.append(H[k]-sum(c*comb(h-2*i,k-i) for i,c in enumerate(g)))
 return g
random.seed(5513);ct=0;best=(1,None)
for it in range(5000):
 p=random.choice([2,3,7,31]);e=random.choice([1,2,4,8]);q=p**e
 h=random.randint(4,13);r=random.randint(1,h+1)
 w=[1];parts=[]
 while r:
  k=random.randint(1,r);r-=k
  b=p**random.choice([i for i in range(1,e+1) if e%i==0])
  t=random.randrange(2);m=random.choice([k,k+1,max(k,b),max(k,q)])
  # U(k,m): affine Vandermonde for m<=q, free matroid otherwise
  if t==0 and m>q:m=k
  w=mul(w,whit(k,m,b,t));parts.append((k,m,b,t))
 g=gam(h,q,w);ct+=1
 roots=np.roots([c/g[0] for c in g[::-1]])
 if any(abs(x.imag)>1e-6*max(1e-20,abs(x)) for x in roots):
  print("Candidate",h,q,parts,g,roots,flush=True);break
 roots=np.sort(roots.real);gap=min(np.diff(roots)/abs(roots[:-1]))
 if gap<best[0]:best=(gap,(h,q,parts,roots))
else:print("No hit among",ct,"projective hyperplanes with affine configurations; closest:",best)
```
