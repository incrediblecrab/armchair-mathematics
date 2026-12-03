```python
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, gcd, isqrt
from time import monotonic
import numpy as np

start = monotonic()
deadline = start + 255
limit = 32767
prime = bytearray(b"\1") * (limit + 1)
prime[:2] = b"\0\0"
for p in range(2, isqrt(limit) + 1):
    if prime[p]:
        prime[p*p::p] = bytes((limit - p*p)//p + 1)

powers = {}
for p in range(2, limit + 1):
    if prime[p]:
        q = p
        while q <= limit:
            powers[q] = p
            q *= p
qs = sorted(powers)
gaps = np.diff(qs)
ranked = []
for n in range(8193, limit + 1, 2):
    if prime[n] or prime[n-2]:
        continue
    i, j = bisect_right(qs, n//2), bisect_right(qs, n)
    g = max(n-qs[j-1], int(gaps[i:j-1].max()), qs[i]-(n+1)//2)
    ranked.append((g, n))
ranked.sort()
print("eligible by maximum gap:", sorted(Counter(g for g,n in ranked).items()), flush=True)

class Incomplete(Exception):
    pass

def check_time():
    if monotonic() >= deadline:
        raise Incomplete("time")

def setbits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def subsets_mod(weights, p):
    a = np.zeros(1 << len(weights), dtype=np.int64)
    b = np.zeros_like(a)
    for i, (x,y) in enumerate(weights):
        h = 1 << i
        a[h:2*h] = (a[:h]+x) % p
        b[h:2*h] = (b[:h]+y) % p
    return a,b

def extend(states, lo, r, p, T0, T2):
    # Bit k means sigma_k differs from (-1)^k. Bit zero stays clear.
    @lru_cache(None)
    def weight(k):
        x = ((-1 if k & 1 else 1) * comb(r, min(k,r-k))) % p
        return x, x * (r-2*k)**2 % p

    ws = [weight(k) for k in range(lo, r+1)]
    g = len(ws)
    l = min(g, 20, (g + len(states).bit_length()-1)//2)
    if g-l > 20:
        raise Incomplete(("half-width", g-l))
    a,b = subsets_mod(ws[:l], p)
    key = a*p+b
    perm = np.argsort(key)
    key = key[perm]
    u,v = subsets_mod(ws[l:], p)
    batch = max(1, 65536//len(u))
    out = []
    for pos in range(0, len(states), batch):
        check_time()
        group = states[pos:pos+batch]
        targets = []
        for m in group:
            x,y = T0 % p,T2 % p
            for k in setbits(m):
                a0,b0 = weight(k)
                x -= a0
                y -= b0
            targets.append((x % p,y % p))
        x,y = np.asarray(targets, dtype=np.int64).T
        want = (((x[:,None]-u) % p)*p + (y[:,None]-v) % p).ravel()
        left = np.searchsorted(key, want)
        hits = np.flatnonzero(key[np.minimum(left,len(key)-1)] == want)
        ends = np.searchsorted(key, want[hits], side="right")
        if len(out) + int(np.sum(ends-left[hits])) > 100000:
            raise Incomplete(("prefix-count > 100000", r, p))
        for idx,end in zip(hits.tolist(), ends.tolist()):
            parent,right = divmod(idx,len(u))
            m = group[parent] | (right << (lo+l))
            for z in range(int(left[idx]),end):
                out.append(m | (int(perm[z]) << lo))
    return out

def exact_pairs(ws):
    pairs = [(0,0)]
    for x,y in ws:
        pairs += [(a+x,b+y) for a,b in pairs]
    return pairs

def finish(n, states, lo, T0, T2):
    s = n//2
    W = [1]
    for k in range(s):
        W.append(-W[-1]*(n-k)//(k+1))
    V = [w*(n-2*k)**2 for k,w in enumerate(W)]
    assert sum(W) == 2*T0 and sum(V) == 2*T2
    d = gcd(*W[lo:]) or 1
    ws = [(W[k]//d,V[k]//d) for k in range(lo,s+1)]
    g = len(ws)
    l = min(g, 19, (g + len(states).bit_length()-1)//2)
    if g-l > 19 or len(states)*(1 << (g-l)) > 10000000:
        raise Incomplete(("exact tail work limit", len(states),g))
    by_first = defaultdict(list)
    for i,(a,b) in enumerate(exact_pairs(ws[:l])):
        by_first[a].append((b,i))
    right = exact_pairs(ws[l:])
    first_matches = 0
    hits = []
    for m in states:
        check_time()
        ks = list(setbits(m))
        x = T0-sum(W[k] for k in ks)
        y = T2-sum(V[k] for k in ks)
        if x % d:
            continue
        x //= d
        for j,(a,b) in enumerate(right):
            matches = by_first.get(x-a, ())
            first_matches += len(matches)
            for c,i in matches:
                if d*(b+c) == y:
                    hits.append(m | (i << lo) | (j << (lo+l)))
    return first_matches,hits

def certificate(n,m):
    lower = [1-((m >> k) & 1) for k in range(n//2+1)]
    F = lower + [1-x for x in reversed(lower)]
    N = n-3
    windows = [0]*4
    w = 1
    for j in range(N+1):
        for h in range(4):
            windows[h] += w*F[h+j]
        if j < N:
            w = -w*(N-j)//(j+1)
    assert windows == [0]*4
    return n, list(setbits(m)), windows

def search(n):
    s = n//2
    E0 = (-1 if s & 1 else 1)*comb(n-1,s)
    assert (n*E0) % (n-2) == 0
    E2 = -(n*E0//(n-2))
    assert E0 % 2 == E2 % 2 == 0
    # Subtract the alternating reference and divide over Z before reducing.
    # This is equivalent for odd p and retains one extra bit at p=2.
    T0,T2 = E0//2,E2//2
    states,lo = [0],1
    peak = (1,None)
    for q in reversed(qs[bisect_right(qs,s):bisect_right(qs,n)]):
        check_time()
        r,p = n-q,powers[q]
        states = extend(states,lo,r,p,T0,T2)
        lo = r+1
        if len(states) > peak[0]:
            peak = (len(states),q)
        if not states:
            return peak,0,s+1-lo,0,[],q
    first,hits = finish(n,states,lo,T0,T2)
    return peak,len(states),s+1-lo,first,hits,None

done,partial = [],[]
for g,n in ranked[:96]:
    try:
        peak,parents,free,first,hits,empty_at = search(n)
    except Incomplete as exc:
        partial.append((n,exc.args[0]))
        if monotonic() >= deadline:
            break
        continue
    done.append(n)
    print("n,maxgap,peak(count,Q),terminal_prefixes,free,integer_M0_zeros,both,empty_at:",
          n,g,peak,parents,free,first,len(hits),empty_at,flush=True)
    if hits:
        for m in hits:
            print("CERTIFICATE (n, lower indices with F=0, four windows):",
                  certificate(n,m),flush=True)
        break
print("finished:",done)
print("incomplete (not excluded):",partial)
```
