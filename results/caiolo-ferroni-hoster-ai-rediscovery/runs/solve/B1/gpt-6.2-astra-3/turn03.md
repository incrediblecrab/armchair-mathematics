```python
from math import comb
from functools import cache
from itertools import combinations
def Gfun(q):
 @cache
 def G(n,k):
  if k<0 or k>n:return 0
  if k==0:return 1
  return G(n-1,k-1)+q**k*G(n-1,k)
 return G
def pgflags(q):
 G=Gfun(q)
 @cache
 def A(d,n,S):
  if not S:return 1
  s=S[-1]
  return sum(G(d,a)*comb(n,s-a)*A(a,s-a,S[:-1]) for a in range(max(0,s-n),min(d,s)+1))
 return A
def gamm(r,f):
 a=[f(tuple(i+1 for i in range(r-1) if m>>i&1)) for m in range(1<<(r-1))]
 for i in range(r-1):
  for m in range(len(a)):
   if m>>i&1:a[m]-=a[m^(1<<i)]
 v=[0]*((r-1)//2+1)
 for t in range(1<<(r-2)):
  if not t & (t<<1):v[t.bit_count()]+=a[(-1-t)%len(a)]
 return v
def disc(v):
 if len(v)==3:
  c,b,a=v
  return b*b-4*a*c
 d,c,b,a=v
 return b*b*c*c-4*a*c**3-4*b**3*d+18*a*b*c*d-27*a*a*d*d
for q in (2,3,7,31,97,512,10007):
 A=pgflags(q)
 for N in (4,q**2,q**3):
  def f(S):
   v=A(6,N,S)
   if S and S[-1]==6:v+=q**6*comb(N,4)*(A(3,4,S[:-1])-A(3,4,S))
   return v
  v=gamm(7,f)
  print("C",q,N,disc(v)<0,[round(a/v[0],6) for a in v])
 for r in (5,6,7,8):
  for d in (3,4,r-1,r,r+2):
   for n in (1,2,4,8,q,q*q,q**3,q**4):
    if n+d<r:continue
    v=gamm(r,lambda S:A(d,n,S))
    if disc(v)<0:print("FOUND trunc",q,d,n,r,v)
```

