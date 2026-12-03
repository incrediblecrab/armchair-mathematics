```python
from itertools import count, islice
from math import gcd
import numpy as np
from sympy import isprime, factorint, totient

primes = list(islice((840*k-1 for k in count(6) if isprime(840*k-1)), 4))
print("primes:", primes)

def experiment(p):
    N, n = p+1, (p-1)//2

    # F_p[i], i^2 = -1. The candidates (t+i)/(t-i) have norm one.
    def mul(z, w):
        a,b = z
        u,v = w
        return ((a*u-b*v) % p, (a*v+b*u) % p)
    def power(z, m):
        w = (1,0)
        while m:
            if m & 1:
                w = mul(w,z)
            z = mul(z,z)
            m >>= 1
        return w

    factors = factorint(N)
    for t in range(1,p):
        h = pow(t*t+1,-1,p)
        g = ((t*t-1)*h % p, 2*t*h % p)
        if all(power(g,N//ell) != (1,0) for ell in factors):
            break
    else:
        raise AssertionError("no generator")
    assert power(g,N) == (1,0)

    z = (1,0)
    cs, ds = [], []
    for k in range(1,n+1):
        z = mul(z,g)
        u = z[0]  # (z + z^-1)/2
        cs.append((u+1)*pow(u-1,-1,p) % p)
        ds.append(N//gcd(k,N))
    assert len(set(cs)) == n and all(pow(c,n,p) == p-1 for c in cs)
    c = np.array(cs, dtype=np.int64)
    orders, label, size = np.unique(ds, return_inverse=True, return_counts=True)
    label = label.reshape(-1)
    assert all(2*int(s) == totient(int(d)) for d,s in zip(orders,size))

    hits = np.zeros((n+1,len(size)), dtype=np.int32)
    new = np.zeros_like(hits)
    first = np.full(n,-1,dtype=np.int32)
    a, b = np.ones_like(c), np.ones_like(c)
    prod = np.ones_like(c)
    assert p**3 + p**2 < 2**63
    for r in range(1,n):
        inv = pow(r+1,-1,p)
        A, B = (2*r+1)*inv % p, r*inv % p
        a,b = b, (A*(c if r & 1 else 1)*b - B*a) % p
        prod = prod*b % p
        idx = np.flatnonzero(b == 0)
        fresh = idx[first[idx] == -1]
        first[fresh] = r+1
        np.add.at(hits[r+1],label[idx],1)
        np.add.at(new[r+1],label[fresh],1)
    assert np.array_equal(first == -1, prod != 0)
    assert hits[n,orders.tolist().index(6)] == 1 and first[cs.index(p-3)] >= 0
    union = new.sum(axis=0)
    assert int(union.sum()) == np.count_nonzero(first >= 0)
    whole = hits == size[None,:]
    rows, cols = np.nonzero(whole)

    def witness(mask):
        I = np.flatnonzero(mask & (prod != 0))
        if not I.size:
            return None
        i = int(I[np.argmin(c[I])])
        y = cs[i]
        u,v,w = 1,1,1
        for r in range(1,n):
            u,v = v, ((2*r+1)*(y if r%2 else 1)*v-r*u)*pow(r+1,-1,p) % p
            w = w*v % p
        assert w == prod[i] != 0
        return (y, ds[i], pow(y,n,p), w)

    print("\np,n,g:",p,n,g)
    print("S, distinct hits, repeated incidences, survivors:",
          int(hits.sum()),int(union.sum()),int(hits.sum()-union.sum()),int(n-union.sum()))
    print("witness (c,d,c^n,product), globally and in d=p+1:",
          witness(np.ones(n,dtype=bool)), witness(label == len(size)-1))
    print("single-row whole blocks (r,d,size,new in that row):",
          [(int(r),int(orders[j]),int(size[j]),int(new[r,j])) for r,j in zip(rows,cols)])
    print("orders fully covered in union:",orders[union == size].tolist())
    print("per order d: distinct-hit-count/block-size/max-hits-in-one-row")
    print(" ".join(f"{d}:{v}/{s}/{m}" for d,v,s,m in zip(orders,union,size,hits.max(axis=0))))
    if not np.any(prod):
        print("counterexample certificate (c,first zero row):",sorted(zip(cs,first.tolist())))

for p in primes:
    experiment(p)
```
