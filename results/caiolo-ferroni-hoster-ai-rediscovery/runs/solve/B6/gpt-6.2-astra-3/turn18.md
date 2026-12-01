```python
from math import comb, log, exp
from fractions import Fraction
import numpy as np, random, time

# Perfect matroid design relaxation: sizes of rank-i flats depend only on i.
# A rank-(j-1) flat inside a rank-j flat contributes N(j,i) to its flag counts.
def calc(ns):
    r=len(ns)-1
    F=[[1]]
    for j in range(1,r+1):
        a=int(j<r)
        h=[0]*(j+a+1)
        for i in range(j):
            m=Fraction(1)
            for k in range(i):
                m*=Fraction(ns[j]-ns[k],ns[i]-ns[k])
            if (j-i)%2==0:m=-m
            for b,c in enumerate(F[i]):
                h[b]+=m*c;h[b+j-i+a]-=m*c
        for b in range(1,len(h)):h[b]+=h[b-1]
        F.append(h[:-1])
    g=[]
    for i in range((r-1)//2+1):
        g.append(F[-1][i]-sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(g)))
    return g
def check(g):
    if min(g)<=0:return True,0
    if len(g)==3:return g[1]**2<4*g[0]*g[2],float(g[1]**2/(4*g[0]*g[2]))-1
    l=[log(c.numerator)-log(c.denominator) for c in g]
    a=(l[0]-l[-1])/(len(g)-1);l=[c+a*i for i,c in enumerate(l)]
    rr=np.sort_complex(np.roots([exp(z-max(l)) for z in l[::-1]]))
    return max(abs(rr.imag)/abs(rr))>1.e-7,min(abs(rr[1:]/rr[:-1]-1))
def go():
    st=time.monotonic();cnt=0;best=(1e10,None)
    random.seed(4532)
    while time.monotonic()-st<150:
        r=random.randint(5,16);qs=sorted(random.choices([1,2,3,4,8,16,128,4096,2**20],k=r-1))
        ns=[0,1];d=1
        for q in qs:
            d*=q;ns.append(ns[-1]+d)
        g=calc(ns);b,z=check(g);cnt+=1
        if b:
            print("possible relaxed PMD parameters",qs,ns,g);return
        if z<best[0]:best=z,qs
    print(cnt,best)
go()
```
