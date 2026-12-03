```python
from fractions import Fraction
from math import isqrt
from sympy import primerange
import numpy as np

# The two highest T/m values were both at p = 13 mod 48. Rank larger
# primes in that class by the expected contribution of rows p//2, p//3, p//4.
def class_number(D):
    # All D used here are negative fundamental discriminants.
    h = 0
    for a in range(1, isqrt((-D)//3) + 1):
        for b in range(D % 2, a + 1, 2):
            c, rem = divmod(b*b - D, 4*a)
            if rem == 0 and a <= c:
                h += 1 if b == 0 or b == a or a == c else 2
    return h

def special_score(p):
    assert p % 48 == 13
    h1, h3, h2 = (class_number(D) for D in (-4*p, -3*p, -8*p))
    assert h1 % 2 == h3 % 2 == (h2-2) % 4 == 0
    return h1//2, h3//2, (h2-2)//4

def scan(p, predicted):
    m = p//2
    nr = np.ones(p, dtype=bool)
    x = np.arange(m+1, dtype=np.int64)
    nr[x*x % p] = False
    c = np.flatnonzero(nr).astype(np.int64)
    assert len(c) == m and (p-1)**3 + (p-1)**2 < 2**63

    prev = np.ones(m, dtype=np.int64)
    curr = prev.copy()
    work = np.empty_like(prev)
    k = np.zeros(m, dtype=np.int32)
    last = np.zeros_like(k)
    zero = np.empty(m, dtype=bool)
    rows = [0, 0]
    for r in range(1, m):
        v = pow(r+1, -1, p)
        a, b = (2*r+1)*v % p, -r*v % p
        np.multiply(curr, a, out=work)
        if r & 1:
            work *= c
        prev *= b
        work += prev
        np.remainder(work, p, out=work)
        np.equal(work, 0, out=zero)
        rows.append(int(np.count_nonzero(zero)))
        k += zero
        last[zero] = r+1
        prev, curr, work = curr, work, prev

    T = sum(rows)
    H = int(np.count_nonzero(k == 0))
    E = int(np.maximum(k-1, 0).sum())
    assert T == int(k.sum()) and H == m-T+E
    special = (m, p//3, p//4)
    observed = tuple(rows[r] for r in special)
    top = sorted(range(m+1), key=lambda r: (-rows[r],r))[:8]
    print("p,m,T,m-T,E,H,T/m:", p,m,T,m-T,E,H,Fraction(T,m))
    print("special rows:", special, "predicted:", predicted, "observed:", observed,
          "T excluding those rows:", T-sum(observed))
    print("largest (row,hits):", [(r,rows[r]) for r in top if rows[r]])
    if H:
        w = int(c[np.flatnonzero(k == 0)[0]])
        s = t = product = 1
        for r in range(1,m):
            s,t = t, ((2*r+1)*(w if r & 1 else 1)*t-r*s)*pow(r+1,-1,p) % p
            product = product*t % p
        assert pow(w,m,p) == p-1 and product != 0
        print("survival certificate (p,c,c^m,full product):", (p,w,p-1,product), flush=True)
    else:
        assert np.all(last > 0)
        print("cover (nonresidue,vanishing row):", list(zip(c.tolist(),last.tolist())), flush=True)

for p in (61,157):
    scan(p,special_score(p))

pool = [(int(p), special_score(int(p))) for p in primerange(100001,120001) if p%48 == 13]
pool.sort(key=lambda t: (-Fraction(sum(t[1]),t[0]//2),t[0]))
print("Candidates in class:", len(pool), "top three by special-hit fraction:", pool[:3], flush=True)
for p,score in pool[:3]:
    scan(p,score)
```
