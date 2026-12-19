```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache

def ceildiv(x, y):
    return -(-x // y)

@lru_cache(None)
def row(m, b):
    # H[j] counts binary rows on the m-cycle with exactly j length-b windows.
    width = m + 1
    trace = 0
    for s in range(b + 1):
        v = [0] * (b + 1)
        v[s] = 1
        for _ in range(m):
            v = [sum(v), *v[:b-1], (v[b-1] + v[b]) << width]
        trace += v[s]
    H = [(trace >> (width*j)) % (1 << width) for j in range(m+1)]
    assert sum(H) == 1 << m
    return H

@lru_cache(None)
def long_window_tail(m, b):
    n = 3*m
    width = n+1
    p = sum(v << (width*j) for j,v in enumerate(row(m,b))) ** 3
    return sum((p >> (width*j)) % (1 << width) for j in range(n//2+1,n+1))

# Independently verify the sharpest absolute gain, without relying on the
# three-row transfer computation. Bound all thresholds at once if possible.
counts = Counter()
direct_cases = []
best = None
ties = []
bound_min = {}
for m in range(4,109):
    if not m % 3:
        continue
    for b in range(3,m):
        for a in range(2,b):
            n, k, h = 3*m, a+b, 3*m//2+1
            q = ceildiv(m-1,b) + min(ceildiv(m,a),2*ceildiv(m,b))
            star = 1 << (n-k)
            forced = star >> q
            if b >= q+2:
                # The actual added count is strictly less than 3*star/2^b.
                deficit = forced - (ceildiv(3*star, 1 << b)-1)
                method = "orientation pairs"
            elif k*(h-k-q) >= n:
                deficit = forced - (n-h)*forced//n
                method = "entropy"
            else:
                deficit, method = 0, ""
            if deficit <= 52:
                added_upper = (n-h)*long_window_tail(m,b)//n
                low = row(m,b)[1]//m * row(m,a)[0] * (1 << (m-a))
                deficit = max(forced,low)-added_upper
                method = "row counts"
            if deficit > 52:
                counts[method] += 1
                bound_min[method] = min(bound_min.get(method, deficit), deficit)
                continue
            assert m <= 8, (m,a,b,deficit)
            direct_cases.append((m,a,b))
            # Directly enumerate ordered triples of row masks. An endpoint
            # witnesses exactly when both row masks have the required run.
            N = [0]*(n+1)
            mask = (1 << m)-1
            def ends(x, length):
                y = x
                for d in range(1,length):
                    y &= ((x << d) | (x >> (m-d))) & mask
                return y
            types = Counter((ends(x,a),ends(x,b)) for x in range(1 << m))
            for (A,B),u in types.items():
                for (C,D),v in types.items():
                    z = (A & D).bit_count()
                    for (E,F),w in types.items():
                        N[z+(C & F).bit_count()+(E & B).bit_count()] += u*v*w
            assert sum(N) == 1 << n and sum(j*x for j,x in enumerate(N)) == n*star
            D = 0
            gains = []
            for r in range(1,(n+1)//2):
                D += r*(N[n-r]-N[r])
                assert D % n == 0
                g = D//n
                gains.append(g)
                if best is None or g > best:
                    best, ties = g, []
                if g == best:
                    ties.append((m,a,b,r,D))
            print("Direct (m,a,b), gains in threshold order:", (m,a,b), gains)
print("Finite triples with certified deficit >52:", dict(counts))
print("Smallest guaranteed deficit by method:", bound_min)
print("Direct triples:",direct_cases,"best absolute gain:",best,"attained at:",ties)
# For m>=109 the earlier sieve is exhaustive. There k<=2m-3 and
# q<=5m/6+2, so the one-witness lower bound is >=2^ceil(m/6+1).
# Either sieve bound gains fewer than 3/4 of that many outsiders.
print("Uniform deficit lower bound for m>=109:",
      (1 << (ceildiv(109,6)+1))//4 + 1)
```
