```python
from math import comb, factorial

D, K = 39, 77
fac = [factorial(i) for i in range(2*K+1)]
binoms = [[comb(m,i) for i in range(m+1)] for m in range(2*K+1)]

# U[k][m] = (m!)^2 [z^m] F_k(z), where F_k is Gessel's determinant.
# Radial Toda: F_{k+1}F_{k-1} = F_k (z F'_k)' - z (F'_k)^2.
U = [[1]+[0]*(2*K), [1]*(2*K+1)]
for k in range(1,K):
    prev, cur = U[-2:]
    nxt = []
    for m in range(len(cur)-1):
        b = binoms[m]
        rhs = cur[m+1] + sum(b[i]*(b[i]-b[i-1])*cur[i]*cur[m+1-i]
                             for i in range(1,m+1))
        nxt.append(rhs - sum(b[i]**2*prev[i]*nxt[m-i] for i in range(1,m+1)))
    U.append(nxt)

der = [1,0]
for j in range(2,D+1):
    der.append((j-1)*(der[-1]+der[-2]))
weights = [[comb(d,j)*der[d-j] for j in range(d+1)] for d in range(D+1)]
def charlier(n):
    c = [1,n-1]
    for j in range(2,D+1):
        c.append((n-j)*c[-1]-(j-1)*c[-2])
    s = [v*v for v in c]
    return [sum(w*v for w,v in zip(row,s)) for row in weights]

def getrow(n):
    nums = charlier(n)
    if n <= K:
        full = [U[n-d][n]-U[n-d-1][n] for d in range(n)]
        assert all(v>0 for v in full) and sum(full)==fac[n]
        a = (full+[0]*(D+1))[:D+1]
        assert all(nums[d]==fac[d]*a[d] for d in range(min(n//2,D)+1))
        return a
    assert all(v%fac[d]==0 for d,v in enumerate(nums))
    return [v//fac[d] for d,v in enumerate(nums)]

scale = 10**12
def examine(n):
    a = getrow(n)
    top = min(32,n-1)
    first = [None]*(top+1)
    witness = []
    min6 = None
    for h in range(7):
        assert all(v>0 if d<n else v==0 for d,v in enumerate(a)), (n,h)
        for d in range(1,top+1):
            x, y = a[d]**2, a[d-1]*a[d+1]
            if first[d] is None and x>=2*y and (x>=3*y or x*x-3*x*y+y*y>=0):
                first[d]=h
            if h==6:
                assert x>3*y, (n,d,"stronger bound failed")
                if y:
                    v=(scale*x//y,n,d)
                    min6 = v if min6 is None else min(min6,v)
            if n==10**6 and d==32:
                witness.append(scale*x//y)
        if h<6:
            a = [a[0]**2]+[a[d]**2-a[d-1]*a[d+1] for d in range(1,len(a)-1)]
    assert None not in first[1:]
    return max(first[1:],default=0), min6, witness

runs = []
minimum = None
for n in range(1,801):
    h,m,_ = examine(n)
    if m is not None:
        minimum = m if minimum is None else min(m,minimum)
    if not runs or runs[-1][2]!=h:
        runs.append([n,n,h])
    else:
        runs[-1][1]=n
print("n<=800: inclusive ranges of first simultaneous protection (empty set at n=1):",runs)
print("minimum (floor(10^12 R6), n, d) for positive neighbor product:",minimum)
h,_,w = examine(10**6)
print("n=1000000, first simultaneous protection:", h)
print("n=1000000, d=32, floor(10^12 R_h) for h=0,...,6:",w)
```
