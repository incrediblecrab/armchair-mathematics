```python
from fractions import Fraction as F
from itertools import product
from math import comb,lcm
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

# Cover every real cost ratio r>0 and every D>=1 by finitely many
# rational dual certificates.  k=min(24,floor(6D)); at k=24 ignore all costs.
b=5
P=[(p,m) for p in range(6) for m in range(min(p,5-p)+1)]
W=[comb(5,p)*comb(5-p,m)*2**(5-p-m)*(1+(p!=m)) for p,m in P]
I=[(i,j) for i in range(6) for j in range(6-i) if i+j]
def phi(p,m,i,j):
    if i+j>p+m: return 0
    return comb(p+m-i,j)*sum((-1)**a*comb(m,a)*comb(p,i-a)
                             for a in range(max(0,i-p),min(i,m)+1))
V={ij:[phi(p,m,*ij) for p,m in P] for ij in I}
def feats(g,k):
    lo6=[0,3,6,9,12][g]
    invhi6=[12,6,4,3,0][g]
    return frozenset((i,j) for i,j in I if k==24 or
                     (6*i+lo6*j if i%2 else 6*j+invhi6*i)<=k)
states=list(product(range(5),range(6,25)))
@lru_cache(None)
def cert(features):
    ij=sorted(features)
    H=[]; h=[]; mu=[0]*len(ij); c=mu.copy()
    for q,((p,m),w) in enumerate(zip(P,W)):
        t=[V[a][q] if a[0]%2 else 0 for a in ij]
        v=[V[a][q] if not a[0]%2 else 0 for a in ij]
        for j in range(len(ij)):
            mu[j]+=w*v[j]; c[j]+=2*w*(p-m)*t[j]
        H.extend([[x-y for x,y in zip(t,v)],[-x-y for x,y in zip(t,v)],v])
        h.extend([0,0,1])
    lp=linprog(-np.array(c),A_ub=H,b_ub=h,A_eq=[mu],b_eq=[512],
               bounds=(None,None),method="highs")
    assert lp.success
    Q=lambda a:F(float(a)).limit_denominator(10**7)
    y=list(map(Q,-lp.ineqlin.marginals)); u=Q(-lp.eqlin.marginals[0])
    den=lcm(*(x.denominator for x in y+[u]))
    A=tuple(int(den*(a-b)) for a,b in zip(y[::3],y[1::3]))
    B=tuple(int(den*(c-a-b)) for a,b,c in zip(y[::3],y[1::3],y[2::3]))
    return den,int(den*u),A,B

def coverage(ce):
    den,u,A,B=ce
    ub=F(sum(max(0,abs(a)+b) for a,b in zip(A,B))+512*u,den*1024)
    ok=set()
    for i,j in I:
        coeff=([a-2*den*w*(p-m) for a,w,(p,m) in zip(A,W,P)] if i%2
               else [b+u*w for b,w in zip(B,W)])
        if sum(x*y for x,y in zip(coeff,V[i,j]))==0: ok.add((i,j))
    return {s for s in states if feats(*s)<=ok and 6*ub**2<=s[1]},ub
certs=list(set(cert(feats(*s)) for s in states))
cov=[coverage(ce) for ce in certs]
un=set(states); keep=[]
while un:
    q=max(range(len(certs)),key=lambda i:len(cov[i][0]&un))
    assert un&cov[q][0]
    un-=cov[q][0];keep.append(q)
print("profiles",P,"\nweights",W)
print("chosen exact duals:",len(keep))
for q in keep:
    d,u,a,b=certs[q]
    print("den,u,upper:",d,u,cov[q][1])
    print("A",list(a),"\nB",list(b))
for g in range(5):
    print("mode",g,"lookup k=6..24:",
          [next(t for t,q in enumerate(keep) if (g,k) in cov[q][0]) for k in range(6,25)])

# The unrestricted five-input optimum is attained, not just an LP bound:
# turn on every orbit pair with Z>=2 and greedily fill the Z=1 shell.
S=[s for s in product((-1,0,1),repeat=5) if sum(s)>0]
take=[s for s in S if sum(s)>=2]
wt=lambda s:2**s.count(0)
rem=256-sum(map(wt,take))
fill=[]
for s in sorted((s for s in S if sum(s)==1),key=wt,reverse=True):
    if wt(s)<=rem:
        rem-=wt(s); fill.append(s)
assert rem==0
take+=fill
print("unrestricted b=5 exact:",F(sum(wt(s)*sum(s) for s in take),256),
      "extra Z=1 points:",fill)
```
