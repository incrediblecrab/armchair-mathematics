```python
from collections import Counter

def subset_sums(ds):
    a = [0]
    for d in ds:
        a += [d+j for j in a]
    return a

A = Counter(subset_sums((3, 7, 11, 231)))
B = Counter(subset_sums((21, 33, 77)))
base = A+B
low = {i:a for i,a in base.items() if i <= 43}
high = {131-i:a for i,a in B.items() if 131-i <= 43}
assert max(base) == 252 and max(B) == 131
assert sum(a*a for w in (base,B) for a in w.values()) == 36

# No pruning depending on p or on the number of unassigned positions.
states = [({0:2}, {0:1}, 2)]
for k in range(1,44):
    target = sum(a*high.get(k-i,0) for i,a in low.items())
    nxt = []
    for L,H,b in states:
        need = target - sum(a*H.get(k-i,0) for i,a in L.items() if i)
        if k == 43:
            print("at depth 42: deviations in low/high, budget, next l+2h:",
                  [{i:w.get(i,0)-v.get(i,0) for i in range(43) if w.get(i,0)!=v.get(i,0)}
                   for w,v in ((L,low),(H,high))], b, need, flush=True)
        for h in (-1,0,1,2):
            l = need-2*h
            b1 = b-l*(l-1)-h*(h-1)
            if b1 >= 0:
                nxt.append((L|({k:l} if l else {}), H|({k:h} if h else {}), b1))
    states = nxt
    if k in (21,25,42,43):
        print("unpruned uniform depth and width:",k,len(states),flush=True)
assert states == [(low,high,0)]
print("unique prefix, low/high:",sorted(low.items()),sorted(high.items()),flush=True)

import numpy as np
import sympy as s
x = s.symbols("x")
def phi(d):
    return s.cyclotomic_poly(d,x,polys=True).set_domain(s.ZZ)

def gcd_degree(a,b,q):
    a = [int(v)%q for v in a]
    b = [int(v)%q for v in b]
    while b and not b[-1]:
        b.pop()
    while b:
        inv = pow(b[-1],-1,q)
        while len(a) >= len(b):
            off = len(a)-len(b)
            c = a[-1]*inv % q
            for j,v in enumerate(b):
                a[off+j] = (a[off+j]-c*v)%q
            while a and not a[-1]:
                a.pop()
        a,b = b,a
    return len(a)-1

def modular_degrees(co,q):
    n = len(co)-1
    f = np.array([a%q for a in co],dtype=np.int64)
    if gcd_degree(f, [i*int(f[i]) for i in range(1,n+1)], q):
        return None
    # Row j represents x^(q*j) modulo f, in ascending coefficients.
    M = np.empty((n,n),dtype=np.int64)
    v = np.zeros(n,dtype=np.int64)
    v[0] = 1
    for j in range(n):
        M[j] = v
        if j+1 < n:
            for _ in range(q):
                lead = int(v[-1])
                v[1:] = v[:-1].copy()
                v[0] = 0
                if lead:
                    v = (v-lead*f[:-1]) % q
    X = np.zeros(n,dtype=np.int64)
    X[1] = 1
    h = X.copy()
    ds = []
    for d in range(1,n//2+1):
        h = (h @ M) % q
        # gcd(f, x^(q^d)-x) collects exactly the irreducibles of degree dividing d.
        newdeg = gcd_degree(f,h-X,q) - sum(e for e in ds if d%e == 0)
        assert newdeg >= 0 and newdeg%d == 0
        ds += [d]*(newdeg//d)
        left = n-sum(ds)
        if left < 2*(d+1):
            if left:
                assert left > d
                ds.append(left)
            break
    assert sum(ds) == n
    return ds

for p in (2,131):
    a,b = phi(462),phi(2*p)
    f = a+b
    gap = abs(a.degree()-b.degree())
    orders = [d for d in s.divisors(gap) if f.rem(phi(d)).is_zero]
    C = s.Poly(1,x,domain=s.ZZ)
    for d in orders:
        C *= phi(d)
    R = f.exquo(C)
    assert C*R == f and R.LC() == 1
    print("p, gap, cyclotomic orders, residual degree:",p,gap,orders,R.degree(),flush=True)
    co = list(map(int,reversed(R.all_coeffs())))
    possible = (1 << (len(co)//2+1))-2
    for q in s.primerange(2,400):
        ds = modular_degrees(co,q)
        if ds is None:
            continue
        mask = 1
        for d in ds:
            mask |= mask << d
        new = possible & mask
        if new != possible:
            print("p, field prime, modular factor degrees, surviving smaller rational degrees:",
                  p,q,ds,[i for i in range(1,len(co)//2+1) if new>>i&1],flush=True)
        possible = new
        if not possible:
            break
    print("certified irreducible by degree intersection:",p,possible == 0,flush=True)
```
