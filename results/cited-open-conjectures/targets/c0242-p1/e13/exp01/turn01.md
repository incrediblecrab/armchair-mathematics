```python
from itertools import product
from math import comb
from functools import lru_cache
from collections import defaultdict
from base64 import b85encode
import json
import zlib
import numpy as np
from sympy import primerange

n = 8196
stride = tuple(683*i for i in range(6))
w = tuple((-1)**i * comb(12, i) for i in range(6))
patterns = [t for t in product(range(3), repeat=6)
            if sum(x*y for x, y in zip(t, w)) % 683 == 0]
assert set(patterns) == {
    (0,0,0,0,0,0), (1,2,2,0,0,1), (0,1,1,2,1,1), (1,0,2,2,2,0)
}
print("Stride enumeration: 729 tested; survivors with unreduced sums:",
      [(t, sum(x*y for x,y in zip(t,w))) for t in patterns])

bits6 = list(product(range(2), repeat=6))
tails = []
for L, R in product(bits6, repeat=2):  # R[i] = F(8191+i), not reflected
    D = [x-y for x,y in zip(L,R)]
    if (all((D[i]-2*D[i+1]+D[i+2]) % 8191 == 0 for i in range(4))
            and L[:4] == R[2:]):
        tails.append((L,R))
assert len(tails) == 4 and all(L == R and L[2:] == L[:-2] for L,R in tails)
print("Aligned tail survivors out of 4096:", [L for L,R in tails])

c, sparse8 = 1, {}
for j in range(8193):
    if c % 8:
        sparse8[j] = (-1)**j*c % 8
    c = c*(8192-j)//(j+1)
assert sparse8 == {0:1, 2048:4, 4096:6, 6144:4, 8192:1}
quarter = set()
for L in product(range(2), repeat=5):
    for xor in (0,1):
        R = tuple(x ^ xor for x in L)  # R[i] = F(6144+i)
        quarter.add(tuple(L[i]+R[4-i] for i in range(5)))
assert all(t == t[::-1] or all(x+y == 2 for x,y in zip(t,t[::-1]))
           for t in quarter)
print("Order-8192 coefficients mod 8:", sparse8,
      "; distinct feasible quarter H words:", len(quarter))

primes = list(reversed(list(map(int, primerange(n//2+1, n+1)))))
print("Large gaps (upper prime, lower prime, next gap):",
      [(p,q,q-r) for p,q,r in zip(primes,primes[1:],primes[2:]) if p-q > 24])

def rows(p):
    d = n-p
    k = np.arange(d+1, dtype=np.int64)
    b = [1]
    for j in range(d):
        b.append(-b[-1]*(d-j)*pow(j+1,-1,p) % p)
    v = np.array(b, dtype=np.int64)
    x = (d-2*k) % p
    out = []
    for r in range(4):
        out.append(v.astype(np.int32))
        v = v*x % p
    assert all(int(np.sum(row)) % p == 0 for row in out)
    return out

# Digits 0,1,2 encode -1,0,1 for both axes E=H-1 and Y=F(k)-F(n-k).
# Their nonzero supports must be complementary, independently at every k.
def half(A, B, p):
    IDs = np.arange(3**len(A), dtype=np.int32)
    q = IDs.copy()
    u, v, mask = (np.zeros_like(q) for _ in range(3))
    for j, (a,b) in enumerate(zip(A,B)):
        digit = q % 3 - 1
        q //= 3
        u += a*digit
        v += b*digit
        mask |= (digit != 0).astype(np.int32) << j
    return u % p, v % p, mask

def axis_solver(A, B, p):
    g = len(A)
    m = 0 if g <= 10 else g//2
    u,v,lmask = half(A[:m],B[:m],p)
    a,b,rmask = half(A[m:],B[m:],p)
    keys = a*p+b
    perm = np.argsort(keys)
    keys = keys[perm]
    sentinel = np.append(keys, np.int32(p*p))

    @lru_cache(None)
    def matches(s,t):
        targets = ((s-u) % p)*p + (t-v) % p
        lo = np.searchsorted(keys, targets)
        ix = np.flatnonzero(sentinel[lo] == targets)
        hi = np.searchsorted(keys, targets[ix], side="right")
        out = []
        for i, stop in zip(ix,hi):
            for j in perm[lo[i]:stop]:
                out.append((int(lmask[i]) | (int(rmask[j]) << m),
                            int(i) + 3**m*int(j)))
        return out
    return matches

def unpack(code, g):
    vals = bytearray(g)
    for i in range(g):
        code, vals[i] = divmod(code,3)
    assert code == 0
    return bytes(vals)

def admissible(h,y,t):
    if any(k < len(h) and h[k] != a for k,a in zip(stride,t)):
        return False
    if len(h) > 2048:
        block = tuple(h[2048:2053])
        if not any(z[:len(block)] == block for z in quarter):
            return False
    for i in (0,1):
        a,b = 2731+i,2734-i
        if b < len(h) and (h[a] != h[b] or y[a]+y[b] != 2):
            return False
    return not any(h[4096:4098])

def advance(front, p):
    r = rows(p)
    start = len(next(item for branch in front.values() for item in branch)[0])
    g = len(r[0])-start
    even = axis_solver(r[0][start:], r[2][start:], p)
    odd = axis_solver(r[1][start:], r[3][start:], p)

    @lru_cache(None)
    def extensions(h,y):
        E = np.frombuffer(h,dtype=np.uint8).astype(np.int32)-1
        Y = np.frombuffer(y,dtype=np.uint8).astype(np.int32)-1
        def need(row,x):
            return -int(row[:start] @ x) % p
        es = even(need(r[0],E), need(r[2],E))
        if not es:
            return []
        ys = odd(need(r[1],Y), need(r[3],Y))
        bymask = defaultdict(list)
        for mask,code in ys:
            bymask[mask].append(code)
        full = (1 << g)-1
        return [(h+unpack(ec,g), y+unpack(yc,g))
                for mask,ec in es for yc in bymask.get(full ^ mask, ())]
    return {t: [(hh,yy) for h,y in branch for hh,yy in extensions(h,y)
                if admissible(hh,yy,t)] for t,branch in front.items()}

assert primes[0] == 8191
front = {}
for t in patterns:
    a = t[0]
    h = bytes([a]*6)
    y = bytes([0,2]*3 if a else [1]*6)  # Fix reflection only for the mixed tail.
    r = rows(8191)
    for j in range(4):
        v = np.frombuffer(y if j%2 else h,dtype=np.uint8).astype(np.int32)-1
        assert int(r[j] @ v) % 8191 == 0
    front[t] = [(h,y)]
last = 8191
for p in primes[1:]:
    if last-p > 24:
        print("Next gap deferred, not excluded:", (last,p))
        break
    front = advance(front,p)
    print("p, depth, oriented prefix counts in stride enumeration order:",
          p, n-p, [len(front[t]) for t in patterns], flush=True)
    last = p
    if not any(front.values()):
        break

checkpoint = [[(h.hex(),y.hex()) for h,y in front[t]] for t in patterns]
packed = b85encode(zlib.compress(json.dumps(checkpoint).encode(),9)).decode()
print("Last exhausted prime:",last)
if len(packed) <= 5000:
    print("Exact checkpoint (base85/zlib/JSON, hex H and Y+1):",packed)
```
