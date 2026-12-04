```python
from math import factorial, prod, comb, isqrt, lcm
from fractions import Fraction as F
from functools import cache
from collections import Counter

n = 64
fac = [factorial(i) for i in range(100)]
d = comb(n, 2)
P = ((13,11,8,6,6,5,4,3,3,2,1,1,1),
     (14,11,8,6,5,4,4,3,3,2,1,1,1,1),
     (8,)*8)
def beta(p):
    return sum(1 << (x+len(p)-1-i) for i,x in enumerate(p))
@cache
def degree(b):
    s = [i for i in range(b.bit_length()) if (b >> i)&1]
    m = sum(s)-comb(len(s),2)
    return fac[m]*prod(x-y for i,x in enumerate(s) for y in s[:i])//prod(fac[x] for x in s)
@cache
def char(b, parts):
    if not parts:
        return degree(b)
    k = parts[0]
    moves = b & ~(b << k) & ~((1 << k)-1)
    ans = 0
    while moves:
        x = moves & -moves
        moves -= x
        y = x >> k
        sign = (-1)**((b & (x-y-1)).bit_count())
        # x-y-1 is not generally the interval mask; use x-2*y.
        sign = (-1)**((b & (x-2*y)).bit_count())
        ans += sign*char(b^x^y,parts[1:])
    return ans
B = tuple(map(beta,P))
D = tuple(map(degree,B))
o = tuple(sum((j-i)**2 for i,row in enumerate(p) for j in range(row))-d for p in P)
assert all(sum(j-i for i,row in enumerate(p) for j in range(row)) == 0 for p in P)
M = 1-F(1,d)
e = F(1,8192)
v = (-F(2*comb(n,3),d)-(M-e)*o[0]-e*o[2])/(o[1]-o[0])
W = (M-e-v,v,e)
assert min(W)>0 and sum(W)==M
base = F(1,d)
L = lcm(d,8192,*( (w/dim).denominator for w,dim in zip(W,D)))
A = tuple(int(L*w/dim) for w,dim in zip(W,D))
C = L//d
print("degrees",D,"omega3",o,"orbit weights",W,flush=True)

# Transpose-split orbit weights make all odd rows zero. On even rows
# use column orthogonality and |chi| <= degree. Resolve the residual
# rows by removing nontrivial rim hooks, then applying the degree formula.
counts = Counter()
exceptions = []
bad = []
low = None
def scan(rem, hi, parts, z0, parity):
    global low
    if parity:
        counts["odd"] += 1
    else:
        z = z0*fac[rem]
        bound = isqrt(z)
        lower = C-sum(a*min(bound,dim) for a,dim in zip(A,D))
        if lower >= L//8192:
            counts["even >=1/8192 by bound"] += 1
        else:
            val = C+sum(a*char(b,parts) for a,b in zip(A,B))
            counts["even exact"] += 1
            if parts in ((),(3,),(2,2)):
                exceptions.append((parts,str(F(val,L))))
                assert val == (L if not parts else 0)
            else:
                if low is None or val<low[0]:
                    low=(val,parts)
                if val < L//8192:
                    bad.append((parts,str(F(val,L))))
    for k in range(min(hi,rem),1,-1):
        m = 1
        zz = z0
        while k*m <= rem:
            zz *= k*m
            scan(rem-k*m,k-1,parts+(k,)*m,zz,parity^(((k-1)*m)&1))
            m += 1
scan(n,n,(),1,0)
print("cycle verification",counts,"pinned",exceptions,"exceptions to margin",bad[:30],
      "smallest other exact", (str(F(low[0],L)),low[1]) if low else None,flush=True)

# Size distribution for the remaining occupancy computations.
orders=Counter()
def groups(rem,hi,b):
    if b%4032==0:
        return
    if b>4032:
        orders[b] += 1
    for k in range(min(rem,hi),1,-1):
        groups(rem-k,k,b*fac[k])
groups(64,7,1)
print("deficient rows by order bit length",sorted(Counter(
    {k:sum(v for b,v in orders.items() if b.bit_length()==k)
     for k in {b.bit_length() for b in orders}}).items()))
print("square degree unit-K suffices from order",isqrt(1008*8192*D[2])+1)
```
