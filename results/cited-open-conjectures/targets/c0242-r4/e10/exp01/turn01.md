```python
from collections import Counter
from functools import lru_cache
from math import comb, isqrt, prod

# Base cases and induction steps for (3/2)^b > (5b)^3 and
# 1250^b > (5b)^3 * 4^(5b), for every b >= 100.
assert 3**100 > 2**100 * 500**3 and 3*100**3 > 2*101**3
assert 1250**100 > 500**3 * 4**500 and 1250*100**3 > 4**5 * 101**3
# Dusart's x >= 396738 bound has 25 log(x)^2 > 1249 here.
assert 3**8 < 400000 and 25*8**2 > 1249

limit = 800000
prime = bytearray(b'\x01') * (limit + 1)
prime[:2] = b'\x00\x00'
for p in range(2, isqrt(limit) + 1):
    if prime[p]:
        prime[p*p::p] = b'\x00' * ((limit-p*p)//p + 1)

def longest_run(L):
    last, best = 0, (0, 0, 0)
    for k in range(2, L+2):
        if k == L+1 or prime[k]:
            if k-last-1 > best[0]:
                best = (k-last-1, last+1, k-1)
            last = k
    return best

L = limit
while True:
    run = longest_run(L)
    print("sieve limit, longest prime-free length and inclusive endpoints:", L, run)
    B = max(99, run[0])
    if B == 99 or 1250*B >= L:
        break
    L = 1250*B
print("exhaustive upper bound on b:", B)

def moments(n, support, count=5):
    terms = [((1 if k%2 == 0 else -1)*comb(n,k), 2*k-n) for k in support]
    return tuple(sum(c*y**j for c,y in terms) for j in range(count))

stats = {mode: Counter() for mode in ("support", "cuts")}
endpoint = []
survivors = []
hits = []
raw = 0
for b in range(2, B+1):
    for W in range(2*b+1, 5*b):
        mode = "support" if W%2 else "cuts"
        st = stats[mode]
        fb = b*(W-b)*(W-2*b)

        @lru_cache(None)
        def ratio(A):
            return comb(A+W,b), comb(A+b,b)

        for a in range(1,b):
            raw += 1
            # Five zero moments force the signs of the six masses to
            # alternate. Support then needs odd gaps; cuts need even gaps.
            if b%2 or a%2 != W%2:
                continue
            st["alternating signs"] += 1
            if a*(W-a)*(W-2*a) <= fb:
                continue
            st["a vs b inequality"] += 1
            P = W*a*(W-a)
            Q = (b-a)*(W-2*b)*(W-a-b)
            if P <= Q:
                continue
            st["ratio above one"] += 1

            def diff(A):
                u,v = ratio(A)
                return u*Q-v*P

            d0 = diff(0)
            if d0 < 0:
                continue
            if d0 == 0:
                A = 0
            else:
                lo,hi = 0,1
                while diff(hi) > 0:
                    lo,hi = hi,2*hi
                while hi-lo > 1:
                    mid = (lo+hi)//2
                    if diff(mid) > 0:
                        lo = mid
                    else:
                        hi = mid
                A = hi
                if diff(A) != 0:
                    continue
            st["integer endpoint-to-b match"] += 1
            endpoint.append((mode,a,b,W,A))
            Pa = W*b*(W-b)
            Qa = (b-a)*(W-2*a)*(W-a-b)
            if comb(A+W,a)*Qa != comb(A+a,a)*Pa:
                continue
            st["both ratios"] += 1
            S = (0,a,b,W-b,W-a,W)
            N = 2*A+W
            nodes = tuple(A+s for s in S)
            scores = [comb(N,A+s)*abs(prod(s-t for t in S if t!=s)) for s in S]
            assert len(set(scores)) == 1
            if mode == "support":
                n, support = N, nodes
            else:
                n = N+1
                support = tuple(k for u,v in zip(nodes[::2],nodes[1::2])
                                for k in range(u+1,v+1))
            M = moments(n,support)
            record = (mode,a,b,W,A,n,support,M)
            survivors.append(record)
            if 0 < len(support) < n+1 and M[:4] == (0,0,0,0):
                hits.append(record)
        ratio.cache_clear()

print("raw (a,b,W) triples:", raw)
for mode,st in stats.items():
    print(mode,dict(st))
print("endpoint matches (mode,a,b,W,A):",endpoint)
print("both-ratio survivors (mode,a,b,W,A,n,support,M0..M4):",survivors)
print("nonconstant certified hits:",hits)

# Independent small-grid check, including the opposite reflection parities
# and spans discarded by the analytic inequalities.
from itertools import combinations
small = set()
for N in range(5,33):
    for left in combinations(range((N+1)//2),3):
        nodes = left + tuple(N-k for k in reversed(left))
        A = left[0]
        a,b,W = left[1]-A,left[2]-A,N-2*A
        for mode in ("support","cuts"):
            if mode == "support":
                n,support = N,nodes
            else:
                n = N+1
                support = tuple(k for u,v in zip(nodes[::2],nodes[1::2])
                                for k in range(u+1,v+1))
            if moments(n,support,4) == (0,0,0,0):
                small.add((mode,a,b,W,A))
assert small == {r[:5] for r in survivors if 2*r[4]+r[3] <= 32}
print("direct four-moment matches through N=32, including constants:",sorted(small))
```
