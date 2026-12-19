```python
from math import isqrt, prod
import numpy as np
from sympy import primerange, factorint

# B=7 contains every proposed progression. Exhaust its primes through 10^10,
# recording the actual least successful w, not just the first local survivor.
lo, hi, d = 10_000_002, 10**10, 840
p0 = lo + (431-lo) % d
N = (hi-p0)//d + 1
D, M = 2*d, 2*hi
pr = [int(q) for q in primerange(2, isqrt(M)+1)]
prime = np.ones(N, dtype=bool)
for q in pr:
    if q*q > hi:
        break
    if d % q:
        prime[(-p0*pow(d, -1, q)) % q::q] = False

# For q not dividing D, q^j | (2p0 - 25w^2) + D*k is one class of k.
# Remove odd-valuation layers q^j | m, q^(j+1) not dividing m.
layers = []
for q in pr:
    if q % 4 != 3 or D % q == 0:
        continue
    a = q
    while a <= M:
        b = a*q
        layers.append((a, pow(D,-1,a), b, pow(D,-1,b) if b <= M else None))
        a *= q*q

def successful(active, w):
    c = 2*p0 - 25*w*w
    assert c > 0 and w % 4 != 0
    hit = active.copy()
    for q in (3, 7):
        if c % q:
            continue
        # v_q(m)=1+v_q(c/q + (D/q)k); keep odd valuation of the latter.
        local = np.zeros(N, dtype=bool)
        a, val = q, True
        while a*q <= M:
            r = (-(c//q)*pow(D//q,-1,a)) % a
            local[r::a] = val
            a *= q
            val = not val
        hit &= local
    for a, ia, b, ib in layers:
        r = (-c*ia) % a
        if r >= N:
            continue
        if ib is not None:
            s = (-c*ib) % b
            if s < N:
                keep = hit[s::b].copy()
                hit[r::a] = False
                hit[s::b] = keep
                continue
        hit[r::a] = False
    # The odd part of m is 1 mod 4, so the number of distinct primes 3 mod 4
    # of odd valuation is even. If any exist, the least is <= sqrt(m).
    return hit

def obstruction(m):
    return next((int(q) for q,e in factorint(m).items()
                 if q % 4 == 3 and e % 2), None)

def witness(p, w):
    m = 2*p - 25*w*w
    for a in range(1, isqrt(m)+1, 2):
        b = isqrt(m-a*a)
        if a*a + b*b != m:
            continue
        u = a if a % 5 == 1 else -a
        v = b if b % 5 == 1 else -b
        x,y,z = (u-1)//10, (v+5*w-1)//10, (v-5*w-1)//10
        n = (p-1)//10
        assert (10*x+1, 5*(y+z)+1, y-z) == (u,v,w)
        assert x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2 == n
        return n,(u,v,w),(x,y,z)
    raise AssertionError((p,w))

active = prime.copy()
least = np.zeros(N, dtype=np.int32)
left, w = int(active.sum()), 0
print("All B=7 primes in range:", left, flush=True)
while left > 1500:
    w += 1
    if w % 4 == 0:
        continue
    hit = successful(active, w)
    least[hit] = w
    active[hit] = False
    left -= int(hit.sum())
print("Bulk sieve through w =", w, "undecided =", left, flush=True)

for k in np.flatnonzero(active):
    k = int(k)
    p = p0+d*k
    W = isqrt(2*p)//5
    for j in range(w+1, W+1):
        if j % 4 and obstruction(2*p-25*j*j) is None:
            least[k] = j
            break
    else:
        cert = [obstruction(2*p-25*j*j) for j in range(W+1)]
        assert all(q is not None for q in cert)
        print("MISS:", p, (p-1)//10, "blocker indexed by w:", cert, flush=True)
        raise SystemExit

idx = np.flatnonzero(prime)
ps, ws = p0+d*idx, least[idx]
assert np.all(ws > 0)
selection = np.ones(len(ps), dtype=bool)
for B in (7,11,19,23,31,43,47):
    if B > 7:
        selection &= (ps % B == (B+1)//2)
    if not selection.any():
        print("B", B, "no primes in interval")
        continue
    peak = int(ws[selection].max())
    p = int(ps[selection & (ws == peak)][0])
    print("B", B, "tested", int(selection.sum()), "misses 0",
          "max least w", peak, "number attaining", int((selection & (ws == peak)).sum()),
          "first attaining p", p, "certificate (n,(u,v,w),(x,y,z))", witness(p,peak),
          flush=True)
    if B == 7:
        blockers = [obstruction(2*p-25*j*j) for j in range(peak)]
        assert all(q is not None for q in blockers)
        print("Exact least-w certificate: smallest prime 3 mod 4 of odd valuation "
              "in each earlier slice, indexed from w=0:",
              [min(int(q) for q,e in factorint(2*p-25*j*j).items()
                   if q % 4 == 3 and e % 2) for j in range(peak)], flush=True)

# A w with no prime 3 mod 4 dividing 25w^2-1 cannot be blocked by any
# selected q, for any B, since 2p=1 mod q. All w here fit even the smallest t.
Wmin = isqrt(2*int(ps[0]))//5
stable = [j for j in range(1,Wmin+1) if j % 4 and
          all(q % 4 != 3 for q in factorint(25*j*j-1))]
print("Unconditionally surviving w <=", Wmin, "for every B:", stable)
```
