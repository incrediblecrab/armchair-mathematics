```python
from math import comb
from fractions import Fraction
from collections import Counter
import numpy as np
from sympy import primerange

U = sum(1 << (16*s) for s in range(4))
G = np.uint64(32768*U)

def interval(lo, hi):
    return ((1 << (hi-lo+1))-1) << lo if lo <= hi else 0

def indices(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length()-1
        bits ^= b

def scatter(x, keys):
    return sum(1 << keys[j] for j in indices(x))

def support(n, p):
    a, r = divmod(n-3, p)
    assert a in (1, 2) and r+3 < p
    return sum(interval(h*p, h*p+r+3) for h in range(a+1))

def bound(N, T):
    q = Fraction(T, N-T+1)
    return q/(1-q*q) + 2*q*(1+q*q)/((N-2*T)*(1-q*q)**2)

def closure(n, known, state):
    N = n if n % 2 else n-1
    h = N//2
    for bit, forced in ((0, known & ~state), (1, known & state)):
        bad = interval(0, N) & ~forced
        l = (bad & interval(0, h)).bit_length()-1
        right = bad & interval(h+1, N)
        r = (right & -right).bit_length()-1 if right else N+1
        T = max(l, N-r)
        if T < 0:
            return (bit, T, "constant prefix")
        if 2*T < N and bound(N, T) < 1:
            return (bit, T, str(bound(N, T)))
    return None

def join(n, p, E, known, states):
    m = n-3
    a, r = divmod(m, p)
    ker = [1]
    for i in range(1, r+1):
        ker.append(-ker[-1]*(r-i+1)*pow(i, -1, p) % p)
    coeff = np.zeros(m+1, dtype=np.int64)
    for h in range(a+1):
        coeff[h*p:h*p+r+1] = ((-1)**h*comb(a,h)*np.array(ker)) % p
    assert np.array_equal(coeff, np.fromiter((x % p for x in E), np.int64))
    C = np.zeros((n+1,4), dtype=np.int64)
    for s in range(4):
        C[s:s+m+1, s] = coeff
    sup = support(n,p)
    free = list(indices(sup & ~known))
    d = len(free)
    split = (d+1)//2
    left, right = free[:split], free[split:]
    bias, pp = np.uint64((32768-p)*U), np.uint64(p)

    def red(z):
        return z - ((((z+bias) & G) >> np.uint64(15))*pp)

    def pack(v):
        return sum(int(x) << (16*s) for s,x in enumerate(v))

    def table(keys):
        v = np.empty(1 << len(keys), dtype=np.uint64)
        v[0] = 0
        for j,k in enumerate(keys):
            h = 1 << j
            v[h:2*h] = red(v[:h]+np.uint64(pack(C[k])))
        return v

    planes = [[int.from_bytes(np.packbits((C[:,s] >> j) & 1,
                                          bitorder="little").tobytes(), "little")
               for j in range(p.bit_length())] for s in range(4)]
    def target(x):
        return pack([-sum((x & b).bit_count() << j for j,b in enumerate(row)) % p
                     for row in planes])

    targets = [target(x) for x in states]
    ext = {t: [] for t in set(targets)}
    L = table(left)
    order = np.argsort(L, kind="quicksort")
    S = L[order]
    del L
    block = min(18, len(right))
    R, H = table(right[:block]), table(right[block:])
    for h, off in enumerate(H):
        V = red(R+off)
        for t, matches in ext.items():
            Q = red(np.uint64(t+p*U)-V)
            if len(Q) >= 32768:
                perm = np.argsort(Q, kind="quicksort")
                Q = Q[perm]
            else:
                perm = None
            at = np.searchsorted(S, Q)
            hits = np.flatnonzero(S[np.minimum(at, len(S)-1)] == Q)
            for j in hits:
                z = int(j if perm is None else perm[j]) | (h << block)
                b = scatter(z, right)
                i = int(at[j])
                while i < len(S) and S[i] == Q[j]:
                    matches.append(b | scatter(int(order[i]), left))
                    i += 1
    out = [x | z for x,t in zip(states, targets) for z in ext[t]]
    assert len(out) == len(set(out))
    print("join", n, p, "free", d, "parents", len(states), "targets", len(ext),
          "matches", len(out), flush=True)
    return known | sup, out

def describe(n, known, states):
    blocks = []
    k = 0
    while k <= n:
        if not (known >> k) & 1:
            k += 1
            continue
        lo = k
        while k <= n and (known >> k) & 1:
            k += 1
        blocks.append((lo,k-1))
    def code(x,lo,hi):
        w = hi-lo+1
        mask = (1 << w)-1
        z = (x >> lo) & mask
        alt = (mask//3 if w % 2 == 0 else (mask+2)//3)
        if z == 0: return "zero"
        if z == mask: return "one"
        if z == alt: return "alt-first-1"
        if z == mask^alt: return "alt-first-0"
        return hex(z)
    print("checkpoint", n, blocks,
          [tuple(code(x,l,h) for l,h in blocks) for x in states[:16]],
          "of",len(states), flush=True)

for n in (8240,8246,8247):
    m = n-3
    E = [1]
    for i in range(1,m+1):
        E.append(-E[-1]*(m-i+1)//i)
    w = n-8147+1
    end = (1 << w)-1
    alt = sum(1 << j for j in range(1,w,2))
    center = interval(4093,n-4093)
    known = end | center | (end << 8147)
    ends = [0, alt | (alt << 8147)]
    if n == 8247:
        ends.append(end << 8147)
    states = [x|c for x in ends for c in (0,center)]
    ps = {int(p):support(n,int(p)) for p in primerange(3001,m+1)
          if (m//p in (1,2) and m%p+3 < p and
              p < 8147 and p not in (4111,4099,4093))}
    # The cheapest-prime order depends only on the assigned index mask.
    future = ps.copy()
    K = known
    schedule = []
    while future:
        p = min(future, key=lambda p: ((future[p] & ~K).bit_count(),-p))
        A = future.pop(p)
        schedule.append((p,(A & ~K).bit_count()))
        K |= A
        if closure(n,K,0):
            break
    print("planned (prime,new bits) to first possible closure",n,schedule,flush=True)
    for p,d in schedule:
        if d > 46:
            print("next wide join", n,p,d,flush=True)
            break
        known, states = join(n,p,E,known,states)
        closed, live = Counter(), []
        for x in states:
            proof = closure(n,known,x)
            if proof is None:
                live.append(x)
            else:
                closed[proof] += 1
        if closed:
            print("exact closures (central bit,T,B):", n,dict(closed),flush=True)
        states = live
        if not states:
            break
    describe(n,known,states)
```
