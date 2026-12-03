```python
from pathlib import Path
from functools import lru_cache
import pickle, shutil, time

# Five bits per part, largest part first.  Evaluate each signed Schur
# coefficient polynomial at B; balanced base-B digits recover its coefficients.
# Even at rank 11, each final digit has magnitude <= 2^55 (numerator choices).
BITS = 64
B = 1 << BITS
MASK = B - 1
def digits(p, N):
    out = []
    for _ in range(N + 1):
        a = p & MASK
        if a >= B//2:
            a -= B
        out.append(a)
        p = (p-a) >> BITS
    assert p == 0
    return out

def pack(parts):
    p = 0
    for v in parts:
        p = (p << 5) | v
    return p

def step(D, r):
    # Prepend lambda_1=2r to the rank-r staircase. Choosing j factors
    # t*x_i from its new incident pairs multiplies the tail by e_j.
    # Vertical Pieri, then alternant straightening, gives the new Schur row.
    ones = [pack([1]*i) for i in range(r+1)]
    lows = [(1 << (5*i))-1 for i in range(r+1)]
    opts = []
    for v in range(1 << r):
        j = v.bit_count()
        h = 2*r-j
        inc = sum(((v >> i) & 1) << (5*i) for i in range(r))
        opts.append((v & ~(v >> 1), j, h, h << (5*r), inc))
    @lru_cache(None)
    def legal(eq):
        return [(j,h,head,inc) for bad,j,h,head,inc in opts if not (bad & eq)]
    R = {}
    top = 5*(r-1)
    for mu, f in D.items():
        eq = sum(1 << i for i in range(r-1)
                 if ((mu >> (5*i)) & 31) == ((mu >> (5*i+5)) & 31))
        shifted = [f << (BITS*j) for j in range(r+1)]
        for j,h,head,inc in legal(eq):
            u = mu + inc
            if (u >> top) <= h:
                key = head | u
                a = shifted[j]
            else:
                c = 0
                while c < r and ((u >> (top-5*c)) & 31) > h+c+1:
                    c += 1
                if c < r and ((u >> (top-5*c)) & 31) == h+c+1:
                    continue
                q = 5*(r-c)
                key = (((u >> q)-ones[c]) << (q+5)) | ((h+c) << q) | (u & lows[r-c])
                a = -shifted[j] if c & 1 else shifted[j]
            R[key] = R.get(key, 0) + a
    return {m:f for m,f in R.items() if f}

start = time.monotonic()
print("C++ compiler:", shutil.which("g++") or shutil.which("clang++"), flush=True)
D = {0:1}
for r in range(1,10):
    D = step(D,r)
    n = r+1
    N = n*(n-1)//2
    assert digits(D[pack(range(2*r,-1,-2))],N)[0] == 1
    assert digits(D[pack([r]*n)],N)[N] == 1
    if n == 6:
        assert digits(D[pack((6,6,6,4,4,4))],N) == [0]*8+[1,2,3,-1]+[0]*4
    if n >= 9:
        neg = [0]*(N+1)
        for f in D.values():
            for k,c in enumerate(digits(f,N)):
                neg[k] += c < 0
        print("negative Schur entry counts", n, [(k,v) for k,v in enumerate(neg) if v], flush=True)
        with Path(f"stair_schur_{n}.pkl").open("wb") as fd:
            pickle.dump(D,fd,protocol=5)
    print("rank",n,"nonzero Schur polynomials",len(D),"elapsed",round(time.monotonic()-start,2),flush=True)
```
