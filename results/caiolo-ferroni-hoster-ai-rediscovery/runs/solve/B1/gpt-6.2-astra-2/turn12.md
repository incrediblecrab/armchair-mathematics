```python
from math import comb
from fractions import Fraction
from itertools import product
from functools import cache

def affine(q,m):
    A=q**4
    L=q**3*(q**3+q**2+q+1)
    P=q**2*(q**2+1)*(q**2+q+1)
    T=A*comb(m,2)+comb(m,3)
    B=m*q**2*(q**2+1)
    return (1,A+m,L+A*m+comb(m,2),q*L+2*(A*m+comb(m,2)),
            P+T,q**2*P+B+3*T,(q**2+q)*P+q**2*B+3*T,
            q*(q**2+q)*P+2*q**2*B+6*T)

@cache
def terms(r,extra):
    dims=(4,4,1) if extra else (4,4)
    K=1<<(r-1)
    d={}
    grid=list(product(*(range(n+1) for n in dims)))
    def rec(p,S,m,n):
        entry=d.setdefault((m,n),[0]*K)
        entry[S]+=1
        for v in grid:
            j=sum(v)
            if j>=r or j<=sum(p) or any(x>y for x,y in zip(p,v)):continue
            rec(v,S|1<<(j-1),m|(1<<(v[0]-1) if 0<v[0]<4 else 0),
                n|(1<<(v[1]-1) if 0<v[1]<4 else 0))
    rec((0,)*len(dims),0,0,0)
    out={}
    for pair,a in d.items():
        for j in range(r-1):
            for i in range(K):
                if i>>j&1:a[i]-=a[i^(1<<j)]
        g=[0]*((r-1)//2+1)
        for t in range(K//2):
            if t&(t<<1)==0:g[t.bit_count()]+=a[K-1-t]
        out[pair]=g
    return out
def gamma(r,e,A,B):
    g=[0]*((r-1)//2+1)
    for (m,n),w in terms(r,e).items():
        for j,u in enumerate(w):g[j]+=A[m]*B[n]*u
    return g
def discr(g):
    if len(g)==3:return g[1]**2-4*g[0]*g[2]
    d,c,b,a=g
    return b*b*c*c-4*a*c**3-4*d*b**3-27*d*d*a*a+18*a*b*c*d
A=affine(97,4705)
for r,e in [(8,False),(7,False),(7,True)]:
    g=gamma(r,e,A,A)
    h=[sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(g) if 0<=i-j<=r-1-2*j) for i in range(r)]
    print(r,e,'h=',h,'disc sign=',discr(g)>0,flush=True)
cs=[sum(A[s] for s in range(8) if s.bit_count()==k) for k in range(4)]
# reciprocity: (-1)^4 Z(-m)
def W(m):return sum((-1)**(k+1)*v*comb(m+k,k+1) for k,v in enumerate(cs))
print('W(1..4)',[W(m) for m in range(1,5)])
import sympy as sp
x=sp.symbols('x')
w=sum((-1)**(k+1)*v*sp.prod(x+i for i in range(k+1))/sp.factorial(k+1) for k,v in enumerate(cs))
print('log-concavity of W at x>=1:',sp.Poly((w*w-w.subs(x,x-1)*w.subs(x,x+1)).subs(x,x+1),x).all_coeffs())
types=[affine(q,m) for q in (3,7,23,97,257,1009) for m in (0,1,(q*q+1)//2,q*q+q+1)]
for q in (2,7,97,1009,100003):
    N=q**3+q*q+q+1; L=(q*q+1)*(q*q+q+1); P=N;v=q*q+q+1
    types.append((1,N,L,L*(q+1),P,P*v,P*v,P*v*(q+1)))
    n=q+5
    types.append((1,n,comb(n,2),2*comb(n,2),comb(n,3),3*comb(n,3),3*comb(n,3),6*comb(n,3)))
for i,A in enumerate(types):
    for j,B in enumerate(types[:i+1]):
        for r,e in ((5,False),(6,False),(7,False),(8,False),(7,True),(8,True)):
            g=gamma(r,e,A,B)
            if discr(g)<0:print('HIT',i,j,r,e,g,flush=True);raise SystemExit
print('no hit')
```
