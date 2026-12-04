```python
from itertools import product
from collections import Counter
import numpy as np

def conv(a, b):
    n = len(a)
    w = np.convolve(a, b)
    h = w[:n].copy()
    h[:n-1] += w[n:]
    return h % 3

def solve(a, h):
    # For n a power of 3, a(X)^n = a(1) modulo X^n-1 over F_3.
    n = len(a)
    unit = int(sum(a) % 3)
    assert unit
    ans, power, k = h * unit % 3, a, n-1
    while k:
        if k & 1:
            ans = conv(power, ans)
        power = conv(power, power)
        k >>= 1
    return ans

def cancel(a):
    # All slopes are nonzero, but (a*v)[0]=0. Requires support size != 1.
    nz = np.flatnonzero(a)
    m = len(nz)
    neg = (2*m) % 3
    assert neg <= m
    v = np.ones(len(a), dtype=int)
    for j,l in enumerate(nz):
        v[-l % len(v)] = ((-1 if j < neg else 1) * a[l]) % 3
    return v

def witness(c, H):
    # x,y are the multiplicities selected from the doubled identity and
    # circulant bases. H is the sum of the three arbitrary appended terms.
    r, s = len(c), len(c)//3
    if sum(c) % 3 == 2:
        a = c.copy()
        a[0] -= 1
        y = solve(a, (-H-2) % 3)
        return 2-y, y, 3, "use all appended"

    A = c.reshape(3,s).sum(axis=0) % 3
    shift = 0
    if np.count_nonzero(A) >= 2:
        v = cancel(A)
        # Within each fiber i,i+s,i+2s, the y digits have slope v_i
        # and the forced x digits have slope -(A*v)_i. Nonzero slopes
        # contribute 0+1+2. Set x intercepts to 1, except to 2 at i=0,
        # where the slope vanishes: this adds exactly three terms.
        offset = -conv(c, np.concatenate((0*v,v,2*v%3)))[:s]
        want = np.ones(s, dtype=int)
        want[0] = 2
        u = solve(A, (offset-want) % 3)
        tag = "nonmonomial fold"
    else:
        # Shift the columns so the folded circulant is the identity.
        shift = int(np.flatnonzero(A)[0])
        c0,c1,c2 = np.roll(c,-shift).reshape(3,s)
        assert np.array_equal((c0+c1+c2)%3, np.arange(s)==0)
        B = (c1+2*c2) % 3
        B[0] = 0  # Only evaluate B*v at holes v_i=0.
        off = np.flatnonzero(B)
        if len(off) == 1:
            l = int(off[0])
            v = np.ones(s, dtype=int)
            v[0] = v[-l] = 0
            v[-2*l % s] = 2*B[l] % 3
            # At the two holes, (B*v) has values 0 and 2.
        else:
            v = cancel(B)
            v[0] = 0
        # At a hole i, y's constant digit is u_i and x's is
        # ((B*v)_i-u_i) mod 3. Their sum is 3 at 0 and 2 at any other hole.
        u = np.zeros(s, dtype=int)
        u[0] = 1
        tag = "monomial fold, off-diagonal support " + (
            "0" if not len(off) else "1" if len(off)==1 else ">=2")
    y = np.roll(np.concatenate([((u+j*v)%3) for j in range(3)]), -shift)
    return (-conv(c,y))%3, y, 0, tag

def check(c,H,stats):
    x,y,h,tag = witness(c,H)
    r = len(c)
    assert np.all((0<=x)&(x<=2)&(0<=y)&(y<=2))
    assert int(x.sum()+y.sum())+h == 2*r+3
    assert not np.any((x+conv(c,y)+(H if h else 0))%3)
    # This one multiplicity vector represents 2^e indexed subsequences.
    e = int(np.count_nonzero(x==1)+np.count_nonzero(y==1))
    stats[tag] += 1
    return e

rng = np.random.default_rng(20261204)
for r in (3,9):
    stats = Counter()
    es = []
    for c in product(range(3), repeat=r):
        if sum(c)%3:
            es.append(check(np.array(c),rng.integers(3,size=r),stats))
    print("rank",r,"all invertible coefficient vectors, including shifts:",
          sum(stats.values()),sorted(stats.items()),"indexed witness exponents",min(es),max(es))

# Exercise the lifting argument at rank 27: every nonmonomial sum-one fold
# A, and, for the identity fold, every first-moment vector B (arbitrary
# second block moment). These are tests of the formula, not all stencils.
s = 9
stats = Counter()
for digits in product(range(3), repeat=s):
    a = np.array(digits)
    if sum(digits)%3 == 1 and np.count_nonzero(a)>=2:
        c1,c2 = rng.integers(3,size=(2,s))
        c = np.concatenate(((a-c1-c2)%3,c1,c2))
        check(c,rng.integers(3,size=3*s),stats)
    A = (np.arange(s)==0).astype(int)
    c2 = rng.integers(3,size=s)
    c1 = (a-2*c2)%3
    c = np.concatenate(((A-c1-c2)%3,c1,c2))
    check(c,rng.integers(3,size=3*s),stats)
print("rank 27 fold/moment tests:",sum(stats.values()),sorted(stats.items()))
```
