```python
import itertools, math
from collections import Counter
import numpy as np
from scipy.optimize import brentq

# A four-term Walsh spectrum has a parallelogram of masks. If one is
# empty, write the three nonconstant masks as XY, YZ, ZX for disjoint
# parity blocks. If a block is empty there is a full support already.
# Work with spin bias m>0; negative m is conjugate under -f(-x).
# At a fixed point with a nonempty positive mask as the only positive
# term, F(m)<=m/2. A sole negative empty term gives F(m)<m. Thus only
# the two displayed sign patterns need probing.
#
# Optimize over arbitrary coordinate weights exactly at a *given* m:
# equalize weights within a block and write x_i=sqrt(n_i)*r_i. The
# constraints are x_i^2+x_j^2<=1. At an optimum the smaller two x_i
# can be taken equal. If b1>=b2>=b3 are the block gains, the answer is
# hypot(b1,b2+b3) if b1>=b2+b3, else (b1+b2+b3)/sqrt(2).

N=36
grid=np.unique(np.r_[np.linspace(0,.99,199),1-10.**(-np.arange(2,7,.2))])
pw=grid[:,None]**np.arange(2*N+1)
top={}
examples=Counter()

def update(key,val,arg):
    if key not in top or val>top[key][0]:
        top[key]=(val,arg)

for kind in ('one positive, empty','negative XY'):
    sig=(-1,-1,-1) if kind.startswith('one') else (-1,1,1)
    for a in range(1,N+1):
        for b in range(a,N+1):
            for c in range(b if kind.startswith('one') else 1,N+1):
                i,j,k=a+b,b+c,c+a
                # Dividing F-m by (1-m) makes the endpoint root harmless.
                # For negative XY, the stable expression uses 1-m^q
                # and removes the second endpoint factor when c=1.
                if kind=='negative XY':
                    U=-np.expm1(a*np.log(grid[1:]))
                    V=-np.expm1(b*np.log(grid[1:]))
                    T=-np.expm1(c*np.log(grid[1:]))
                    vals=np.r_[1,2*(1-grid[1:])-2*T+T*(U+V)-U*V]
                    def fun(x):
                        if x==0: return 1.
                        u,v,t=(-math.expm1(n*math.log(x)) for n in (a,b,c))
                        return 2*(1-x)-2*t+t*(u+v)-u*v
                else:
                    vals=1-pw[:,i]-pw[:,j]-pw[:,k]-2*grid
                    def fun(x):
                        return 1-x**i-x**j-x**k-2*x
                for l in np.flatnonzero((vals[:-1]>0)!=(vals[1:]>0)):
                    m=brentq(fun,grid[l],grid[l+1],xtol=5.e-15)
                    if m>.999: continue  # numerical survey only
                    dx=(sig[0]*m**(i-1)+sig[2]*m**(k-1))/2
                    dy=(sig[0]*m**(i-1)+sig[1]*m**(j-1))/2
                    dz=(sig[1]*m**(j-1)+sig[2]*m**(k-1))/2
                    s,t,u=sorted((abs(dx)*math.sqrt(a),abs(dy)*math.sqrt(b),
                                  abs(dz)*math.sqrt(c)),reverse=True)
                    gain=math.hypot(s,t+u) if s>=t+u else (s+t+u)/math.sqrt(2)
                    args=(a,b,c,m,dx,dy,dz)
                    examples[kind]+=1
                    for typ in (kind,(kind,'c=1' if c==1 else 'c>=2')):
                        update((typ,'weighted'),gain,args)
                        update((typ,'fixed bias'),m,args)
                    if max(a,b,c)>=12:
                        update((kind,'large-block weighted'),gain,args)
print('numerically located interior fixed points:',examples)
for key in top:
    print(key,top[key])
```
