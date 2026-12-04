```python
from math import comb, factorial
from itertools import accumulate
from hashlib import sha256
import json
import numpy as np

# Recover the staircase numerator from its lower t-half and reciprocity.
b = [
    [0,0,2,2,1], [0,-4,-10,-5,-1], [2,14,10,-7,-4],
    [-6,-9,24,27,-3,-3], [3,-23,-50,8,31,-1,-3],
    [7,35,-7,-77,-6,35,4,-1], [-8,2,76,26,-100,-38,20,2],
    [0,-30,-31,114,94,-72,-38,12,1], [3,13,-53,-96,102,131,-39,-34,3],
    [-1,7,42,-62,-175,40,125,-8,-19,1], [0,-6,12,99,-8,-184,-8,99,12,-6,0],
]
b = [r+[0]*(11-len(r)) for r in b]
b += [r[::-1] for r in b[-2::-1]]
assert sha256(json.dumps([[[3,2,2,2,1],b]],separators=(',',':')).encode()).hexdigest() == \
       'd1814d40bb15dcc07142d5de98945506071d201232c74361a8f4d3695cf43648'

def scalar(k,d):
    return sum(c*comb(d-j*k-i+9,9) for j,row in enumerate(b)
               for i,c in enumerate(row) if i+j*k<=d)

def block(a,s):
    # 9!(1+z)^9 times the binomial kernel of order 9-s, in k,z.
    r=9-s
    f=np.array([[1]],dtype=object)
    for t in range(1,r+1):
        g=np.zeros((t+1,t+1),dtype=object)
        g[:-1,:-1]+=t*f
        g[1:,:-1]+=a*f
        g[:-1,1:]+=(t-1)*f
        g[1:,1:]+=(a+1)*f
        f=g
    out=np.zeros((10,10),dtype=object)
    for i in range(s+1):
        out[:r+1,i:i+r+1]+=(factorial(9)//factorial(r)*comb(s,i))*f
    return out

blocks={(a,s):block(a,s) for a in range(11) for s in range(10)}
def shift(K):
    return np.array([[comb(i,a)*K**(i-a) if i>=a else 0 for i in range(10)]
                     for a in range(10)],dtype=object)

def binom_lower(w,k,d):
    return sum(w[s][l]*comb(d-l*k+9-s,9-s) for s in range(len(w))
               for l in range(d//k+1))

V=b
w=[]
for H in range(1,10):
    w.append([sum(row) for row in V])
    V=[[u-sum(row) for u in list(accumulate(row))[:-1]] for row in V]
    weights=w+[[sum(min(0,u) for u in row) for row in V]]
    boxes=[]
    for j in range(1,11):
        f=sum(weights[s][l]*blocks[j-l,s] for s in range(H+1) for l in range(j+1))
        boxes.append(f if j<10 else f[:,:1])
    P=np.concatenate(boxes,axis=1)
    K=next(k for k in range(1,219) if np.all(shift(k)@P>=0))
    coeff=shift(K)@P
    print("order, cutoff, minimum shifted coefficient", H,K,int(coeff.min()))
    if H in (1,9):
        for k in (2,217):
            print("midpoint k, lower bound, actual",k,binom_lower(weights,k,10*k),scalar(k,10*k))

assert all(scalar(1,d)==0 for d in range(21))
print("first nonzero and midpoint at k=2:",scalar(2,2),scalar(2,20))
```
