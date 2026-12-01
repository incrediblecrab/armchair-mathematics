```python
from math import comb
from functools import cache
from itertools import product
from fractions import Fraction

def Cgamma(q):
 N=q**3
 @cache
 def G(d,k):
  if k<0 or k>d:return 0
  if k==0:return 1
  return G(d-1,k-1)+q**k*G(d-1,k)
 @cache
 def A(d,n,S):
  if not S:return 1
  s=S[-1]
  return sum(G(d,i)*comb(n,s-i)*A(i,s-i,S[:-1]) for i in range(max(0,s-n),min(d,s)+1))
 F=[]
 for m in range(64):
  S=tuple(i+1 for i in range(6) if m>>i&1)
  z=A(6,N,S)
  if m&32:z+=q**6*comb(N,4)*(A(3,4,S[:-1])-A(3,4,S))
  F.append(z)
 return gamma(F,7)

def gamma(F,r):
 F=F.copy()
 for j in range(r-1):
  for m in range(1<<(r-1)):
   if m>>j&1:F[m]-=F[m^(1<<j)]
 return [sum(F[-1-m] for m in range(1<<(r-2)) if m.bit_count()==k and not m&(m<<1)) for k in range(4)]

def A4(q,mode):
 if mode=="G":
  def G(n,i):
   a=b=1
   for j in range(i):a*=q**(n-j)-1;b*=q**(i-j)-1
   return a//b
  p,l,h=[G(6,i) for i in (1,2,3)]
  m=q**3;b=m*q**6;k=k2=q*q+q+1;t=q+1;U=m*l-b*k
 else:
  p=q**4;l=q**3*(q+1)*(q*q+1);h=q*q*(q*q+1)*(q*q+q+1)
  m=(q*q+1)//2 if mode=="K" else q*q+q+1
  b=m*q*q*(q*q+1);k=q*q;k2=q*q+q;t=q;U=0
 u=p*m+comb(m,2);w=p*comb(m,2)+comb(m,3)
 return [1,p+m,l+u,t*l+2*u,h+U+w,k*h+b+(t+1)*U+3*w,k2*h+k*b+(t+1)*U+3*w,t*k2*h+2*k*b+3*t*U+6*w]

@cache
def weights(r,co):
 F=[[[0]*8 for _ in range(8)] for _ in range(1<<(r-1))]
 for m,W in enumerate(F):
  S=[j+1 for j in range(r-1) if m>>j&1]
  for k in range(len(S)+1) if co else (len(S),):
   T=[s-(i>=k) for i,s in enumerate(S)]
   for ds in product(*(range(y-x+1) for x,y in zip([0]+T,T))):
    a=i=j=0
    for s,da in zip(T,ds):
     a+=da;b=s-a
     if a>4 or b>4:break
     if 0<a<4:i|=1<<(a-1)
     if 0<b<4:j|=1<<(b-1)
    else:W[i][j]+=1
 return [[(i,j,w) for i,row in enumerate(W) for j,w in enumerate(row) if w] for W in F]

def square(q,mode,r,co):
 A=A4(q,mode)
 return gamma([sum(w*A[i]*A[j] for i,j,w in W) for W in weights(r,co)],r)

def newton(v):
 a=[]
 while v:
  a.append(v[0]);v=[y-x for x,y in zip(v,v[1:])]
 return a
def verify(gs):
 # Search for two common negative rational separators certified by Newton coefficients.
 for neg in (False,True):
  for a,b in ((1,1),(1,10),(1,2),(1,5),(1,20),(2,1),(1,3),(1,8),(3,2),(1,16),(1,32),(3,4)):
   v=newton([(-1 if neg else 1)*sum((-a)**i*b**(3-i)*x for i,x in enumerate(g)) for g in gs])
   if min(v)>=0 and v[0]>0:
    print(("neg" if neg else "pos"),a,b,"degree",max(i for i,x in enumerate(v) if x),end="; ")
    break
  else:print("no cert",end="; ")
 print()
gs=[Cgamma(q) for q in range(2,36)]
print("C",end=" ");verify(gs)
for mode in ("K","G","P"):
 for r,co in ((7,True),(7,False),(8,False)):
  gs=[square(3+2*i if mode=="K" else 2+i,mode,r,co) for i in range(34)]
  print(mode,r,co,end=" ");verify(gs)
```

