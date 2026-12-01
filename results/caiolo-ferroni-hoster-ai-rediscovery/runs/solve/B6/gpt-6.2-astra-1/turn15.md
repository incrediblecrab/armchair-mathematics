```python
from math import comb,log,exp,expm1
from functools import cache
import numpy as np
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    if k<0 or k>n:return 0
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def subs(n,s,j,q):
    return [(v,G(s,v,q)*G(n-s,j-v,q)*q**((s-v)*(j-v))) for v in range(max(0,j+s-n),min(s,j)+1)]
def calc(n,s,r,q,la,lb): # per-point Poisson rates inside/outside distinguished flat
    @cache
    def span(i,k,j,v):
        # probability of spanning (j,v) in quotient by (i,k).
        # Sum over the actual span, using absence outside it.
        A=q**k*la+(q**i-q**k)*lb; B=q**i*lb
        if j==0:return 1.
        if j==1:return -expm1(- (A if v else B))
        p=1.;ab=0
        for d in range(j):
            for e,N in subs(j,v,d,q):
                a=(q**v-q**e)//(q-1);b=(q**j-q**d)//(q-1)-a
                rate=a*A+b*B
                if rate>740:continue
                t=N*exp(-rate)*span(i,k,d,e)
                p-=t;ab+=abs(t)
        if p<2e-12 and ab>0.1:raise ArithmeticError
        return p
    @cache
    def rec(i,k):
        R=r-i; h=np.full(R,(-1.)**(R+1))
        for j in range(1,R):
            for v,N in subs(n-i,s-k,j,q):
                a=span(i,k,j,v)
                h+=((-1.)**(j+1)*N*a)*np.convolve(np.ones(j+1),rec(i+j,k+v))
        return h
    return rec(0,0)
def margin(h):
    d=len(h)-1;g=[]
    h=h/h[0]
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*g[i] for i in range(j)))
    if min(g)<=0:return None
    k=len(g)-1;l=-log(g[-1])/k
    z=np.roots([exp(log(a)+l*j) for j,a in reversed(list(enumerate(g)))])
    sep=min(abs(a-b)/max(abs(a),abs(b)) for i,a in enumerate(z) for b in z[:i])
    return float(-sep if any(abs(a.imag)>abs(a)*1e-6 for a in z) else sep)
best={}
for q in [3,11,101]:
 for n in range(5,13):
  for s in range(1,n):
   for a in [0.01,0.2,3]:
    for c in [0.1,1,2,3,4,5,7]:
     for la,lb in [(a,a/q**c),(a/q**c,a)]:
      try:h=calc(n,s,n,q,la,lb)
      except ArithmeticError:continue
      m=margin(h)
      if m is None:continue
      if n not in best or m<best[n][0]:best[n]=(m,(q,s,la,lb))
      if m<0:print("annealed candidate",n,q,s,la,lb,h);raise SystemExit
print(best)
```
