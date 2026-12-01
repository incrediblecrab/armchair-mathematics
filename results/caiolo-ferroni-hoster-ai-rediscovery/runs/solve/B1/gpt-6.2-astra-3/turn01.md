```python
from pathlib import Path
src = r'''
from functools import lru_cache
from math import comb
from itertools import combinations, product
import sympy as sp

def cached(f): return lru_cache(None)(f)

def gab(q):
 @cached
 def G(n,k):
  if k<0 or k>n:return 0
  if k==0:return 1
  return G(n-1,k-1)+q**k*G(n-1,k)
 return G

def Cflags(q,N):
 G=gab(q)
 @cached
 def A(d,n,S):
  if not S:return 1
  s=S[-1]
  return sum(G(d,a)*comb(n,s-a)*A(a,s-a,S[:-1]) for a in range(max(0,s-n),min(d,s)+1))
 def f(S):
  v=A(6,N,S)
  if S and S[-1]==6:v+=q**6*comb(N,4)*(A(3,4,S[:-1])-A(3,4,S))
  return v
 return f

def rank4(q,mode,m=None):
 if mode=='gab':
  N1,N2,N3=[gab(q)(6,i) for i in [1,2,3]]
  if m is None:m=q**3
  b=m*q**6; k=q*q+q+1; u=m*N2-b*k; l=q+1
 else:
  N1,N2,N3=q**4,q**3*(q**3+q*q+q+1),q*q*(q*q+1)*(q*q+q+1)
  if m is None:m=(q*q+1)//2 if mode=='klein' else q*q+q+1
  b=m*q*q*(q*q+1); u=0; k=q*q; l=q
 k2=k if mode=='gab' else q*q+q
 D=N1*comb(m,2)+comb(m,3)
 mixed=N1*m+comb(m,2)
 a={():1,(1,):N1+m,(2,):N2+mixed,(3,):N3+u+D,(1,2):l*N2+2*mixed,(1,3):k*N3+b+(l+1)*u+3*D,(2,3):k2*N3+k*b+(l+1)*u+3*D,(1,2,3):l*k2*N3+2*k*b+3*l*u+6*D}
 return a.__getitem__

def prodflags(r,f,s,g):
 @cached
 def alpha(S):
  if not S:return 1
  def rec(i,a,b,A,B):
   if i==len(S):return f(A)*g(B)
   v=0
   for c in range(max(a,S[i]-s),min(r,S[i]-b)+1):
    d=S[i]-c
    v+=rec(i+1,c,d,A+((c,) if a<c<r else ()),B+((d,) if b<d<s else ()))
   return v
  return rec(0,0,0,(),())
 return alpha

def powers(S):
 return (t for i in range(len(S)+1) for t in combinations(S,i))

def gamma(r,f):
 a=[f(tuple(i+1 for i in range(r-1) if m>>i&1)) for m in range(1<<(r-1))]
 for i in range(r-1):
  for m in range(len(a)):
   if m>>i&1:a[m]-=a[m^(1<<i)]
 v=[0]*((r-1)//2+1)
 for t in range(1<<max(0,r-2)):
  if not t & (t<<1):v[t.bit_count()]+=a[(-1-t)%len(a)]
 return v

x=sp.Symbol('x')
def rr(g):
 while g and not g[-1]:g=g[:-1]
 if len(g)<3:return True
 if len(g)==3:return g[1]**2>=4*g[0]*g[2]
 if len(g)==4:
  d,c,b,a=g
  return b*b*c*c-4*a*c**3-4*b**3*d+18*a*b*c*d-27*a*a*d*d>=0
 p=sp.Poly.from_list(g[::-1],x)
 return all(h.count_roots(-sp.oo,0)==h.degree() for h,m in p.sqf_list()[1])
'''
Path("dchow.py").write_text(src)
from dchow import *
for q in (2,3,7,31,97,512,10007):
 for N in (4,q**2,q**3):
  v=gamma(7,Cflags(q,N))
  print("C",q,N,rr(v),[round(float(a/v[0]),6) for a in v])
 for mode in ('gab','klein','pack'):
  if mode=='klein' and q%2==0:continue
  f=rank4(q,mode); g=prodflags(4,f,4,f)
  for r in (5,6,7,8):
   v=gamma(r,g)
   if not rr(v):print("FOUND",q,mode,r,v)
```

