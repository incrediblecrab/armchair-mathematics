```python
from functools import cache
from itertools import product
from math import comb

# Recompute the certificate directly with 3-point lines and Boolean axes.
# n is the original rank; i of the components are 3-point lines.
@cache
def alpha(n, i, A):
    if not A:
        return 1
    r = A.bit_length()
    if r > n:
        return 0
    rest = A ^ (1 << (r-1))
    return sum(comb(i,p)*comb(i-p,q)*3**q*comb(n-2*i,r-2*p-q)
               * alpha(r,p,rest)
               for p in range(i+1) for q in range(i-p+1)
               if 0 <= r-2*p-q <= n-2*i)

@cache
def raw(d,i):
    a = [alpha(12-d,i,A) for A in range(256)]
    if d:
        a = [a[A ^ 128]-a[A] if A & 128 else 0 for A in range(256)]
    for bit in (1,2,4,8,16,32,64,128):
        for A in range(256):
            if A & bit:
                a[A] -= a[A ^ bit]
    return tuple(sum(a[255 ^ S] for S in range(128)
                     if not (S & (S << 1)) and S.bit_count()==j)
                 for j in range(5))

@cache
def C(d,k):
    assert 0 <= 2*k <= 12-d
    return tuple(sum((-1)**(k-i)*comb(k,i)*raw(d,i)[j] for i in range(k+1))
                 for j in range(5))

def signs(q):
    def val(b):
        return sum((-1)**j*b**(4-j)*v for j,v in enumerate(q))
    return q[4], -val(1), val(4), -val(32), q[0]

def profiles(a,b):
    # Triples on a red and b blue available points; upper bounds
    # from pair-disjointness and the degree of each point.
    h = max(0,(a+b-1)//2)
    caps = (comb(a,2),a*b,comb(b,2),a*h,b*h)
    costs = [(comb(j,2),j*(3-j),comb(3-j,2),j,3-j) for j in range(4)]
    ranges = [range(1+min(v//u for v,u in zip(caps,row) if u))
              if j<=a and 3-j<=b else range(1)
              for j,row in enumerate(costs)]
    for ns in product(*ranges):
        if all(sum(n*row[z] for n,row in zip(ns,costs))<=v
               for z,v in enumerate(caps)):
            yield ns

def one_k(k):
    b = 12-2*k
    qs = set()
    for d in (0,1,2):
        for s in range(d+1):
            if s>k or d-s>b:
                continue
            start = list(C(0,k))
            if d:
                start = [u+v for u,v in zip(start,C(d,k-s))]
            for ns in ([(0,0,0,0)] if d==1 else profiles(k-s,b-d+s)):
                q = start.copy()
                for j,n in enumerate(ns):
                    if n:
                        q = [u+n*v for u,v in zip(q,C(3,k-j))]
                qs.add(tuple(q))
    return qs

allq = set()
for k in range(7):
    qs = one_k(k)
    bounds = tuple(map(min,zip(*(signs(q) for q in qs))))
    print("k, distinct, signed minima:", k,len(qs),bounds)
    assert min(bounds[:4])>0 and bounds[4]>=0 and (k or bounds[4]>0)
    allq.update(qs)
print("distinct total, overall minima:",len(allq),
      tuple(map(min,zip(*(signs(q) for q in allq)))))
```
