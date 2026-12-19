```python
from itertools import accumulate
from math import comb
from hashlib import sha256
import json
import numpy as np

# First half of the t=q^11 numerator from turn 1; complete by reciprocity.
b = [
    [0,0,2,2,1],
    [0,-4,-10,-5,-1],
    [2,14,10,-7,-4],
    [-6,-9,24,27,-3,-3],
    [3,-23,-50,8,31,-1,-3],
    [7,35,-7,-77,-6,35,4,-1],
    [-8,2,76,26,-100,-38,20,2],
    [0,-30,-31,114,94,-72,-38,12,1],
    [3,13,-53,-96,102,131,-39,-34,3],
    [-1,7,42,-62,-175,40,125,-8,-19,1],
    [0,-6,12,99,-8,-184,-8,99,12,-6,0],
]
b = [r+[0]*(11-len(r)) for r in b]
b += [r[::-1] for r in b[-2::-1]]
assert sha256(json.dumps([[[3,2,2,2,1],b]],separators=(',',':')).encode()).hexdigest() == \
       'd1814d40bb15dcc07142d5de98945506071d201232c74361a8f4d3695cf43648'

# Keep only the negative part of the error E=(N(q,t)-N(1,t))/(1-q).
# Moving each negative contribution from q^i to q^0 gives a lower
# bound after convolution with the nondecreasing (1-q)^(-9) kernel.
p = [sum(r) for r in b]
h = [sum(max(0,sum(r)-s) for s in list(accumulate(r))[:-1]) for r in b]
def box(a,r):
    # At d=jk+u, write u=(k-1)z/(1+z). This matrix represents
    # (1+z)^r r! binom(ak+u+r,r) in ascending powers of k and z.
    f = np.array([[1]],dtype=object)
    for s in range(1,r+1):
        g = np.zeros((s+1,s+1),dtype=object)
        g[:-1,:-1] += s*f
        g[1:,:-1] += a*f
        g[:-1,1:] += (s-1)*f
        g[1:,1:] += (a+1)*f
        f = g
    return f

P = {}
for j in range(1,11):
    f = sum(p[l]*box(j-l,9) for l in range(j+1))
    e = 9*sum(h[l]*box(j-l,8) for l in range(j+1))
    f[:9,:9] -= e
    f[:9,1:] -= e
    P[j] = f if j<10 else f[:,:1]  # d=10k is the midpoint

def shift(K):
    T = np.array([[comb(i,a)*K**(i-a) if i>=a else 0 for i in range(10)]
                  for a in range(10)],dtype=object)
    return {j:T@f for j,f in P.items()}

def passes(K):
    return all(np.all(f>=0) for f in shift(K).values())

hi=1
while not passes(hi):
    hi*=2
    assert hi<10**13
lo=0
while hi-lo>1:
    mid=(hi+lo)//2
    if passes(mid): hi=mid
    else: lo=mid
K=hi
vals=[int(x) for f in shift(K).values() for x in f.flat]
print("one-sided error h_j:",h)
print("q=1 tail cutoff",K,"certificate coefficients (zero,positive,min positive):",
      vals.count(0),sum(x>0 for x in vals),min(x for x in vals if x>0))
print("first failed certificate entry at K-1:",
      next((j,int(a),int(c),int(f[a,c])) for j,f in shift(K-1).items()
           for a,c in zip(*np.where(f<0))))
def bound(k,d):
    return sum(p[l]*comb(d-l*k+9,9)-h[l]*comb(d-l*k+8,8)
               for l in range(d//k+1))
for k in (K-1,K):
    print("midpoint actual lower bound",k,bound(k,10*k))

# Check the exceptional range directly, without using any forward
# differences of the actual Schur coefficient. Count both halves.
assert K<=6000, "use the already computed chamber certificate for the finite range"
zero=positive=0
van=[]
for k in range(1,K):
    d=10*k
    v=[0]*(d+1)
    for j in range(11):
        for i,c in enumerate(b[j][:d-j*k+1]):
            v[j*k+i]+=c
    for _ in range(10):
        v=list(accumulate(v))
    if min(v)<0:
        i=next(i for i,c in enumerate(v) if c<0)
        print("negative scalar",k,i,v[i])
        break
    z=2*v.count(0)-int(v[-1]==0)
    zero+=z
    positive+=2*d+1-z
    if z==2*d+1: van.append(k)
else:
    print("direct finite range",1,K-1,"zero",zero,"positive",positive,"identically zero k",van)
```
