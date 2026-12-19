```python
from collections import Counter, deque
from functools import lru_cache
from time import monotonic

# Five-strip alternative. By symmetry of the two rectangular factors use a <= b.
# Sort the five strip sizes using symmetry of the skew Schur function.
def strip_counter(L, a, b, M, cap=None):
    e = (M*L, M*L, M*(L-a), M*(L-a))
    start = (M*b, M*b, 0, 0)

    @lru_cache(maxsize=50000)
    def F(s, r):
        # The k largest remaining letters can occupy at most k cells per column.
        # The excess over k cells counts vertical pairs at distance k.
        n = len(r)
        total = sum(r)
        for k in range(1, min(n, 4)+1):
            excess = sum(max(0, e[i+k]-s[i]) for i in range(4-k))
            if sum(r[-k:]) > total-excess:
                return 0
        if n == 1:
            return 1  # Size already matches and the above test is interlacing.

        # A successor t adds r[0] cells, interlaces s, and must reach e in n-1 steps.
        rem = n-1
        lo = [max(0, e[i+rem]-s[i]) if i+rem < 4 else 0 for i in range(4)]
        hi = [e[0]-s[0]] + [min(e[i], s[i-1])-s[i] for i in range(1,4)]
        if any(x > y for x,y in zip(lo,hi)):
            return 0
        d = r[0]
        ans = 0
        for w in range(max(lo[0], d-sum(hi[1:])), min(hi[0], d-sum(lo[1:]))+1):
            f = d-w
            for x in range(max(lo[1], f-hi[2]-hi[3]), min(hi[1], f-lo[2]-lo[3])+1):
                g = f-x
                for y in range(max(lo[2], g-hi[3]), min(hi[2], g-lo[3])+1):
                    t = (s[0]+w, s[1]+x, s[2]+y, s[3]+g-y)
                    ans += F(t, r[1:])
                    if cap is not None and ans >= cap:
                        return cap
        return ans

    return lambda r: F(start, tuple(M*x for x in sorted(r)))

def balanced_neighbors(r):
    for i in range(5):
        for j in range(i+1, 5):
            if r[i] >= r[j]+2:
                t = list(r)
                t[i] -= 1
                t[j] += 1
                yield tuple(sorted(t, reverse=True))

# Every positive sorted content of sum 2L+2, with parts <= L, is dominated
# by root. Moving down in dominance cannot decrease a skew Kostka number:
# expand the skew Schur function positively in straight Schur functions.
begin = monotonic()
tot = Counter()
for L in range(3, 33):
    stats = Counter()
    examples = {}
    root = (L, L-1, 1, 1, 1)
    for a in range(1, (L-1)//2+1):
        b = L-1-a
        H1 = strip_counter(L,a,b,1,4)
        H2 = strip_counter(L,a,b,2)
        queue, seen = deque([root]), {root}
        while queue:
            r = queue.popleft()
            h = H1(r)
            stats["visited"] += 1
            if h == 3:
                q = H2(r)
                stats[q] += 1
                examples.setdefault(q, (a,b,r))
                if q not in (5,6):
                    print("DISCREPANCY:", L,a,b,r,"H(1),H(2) =",h,q, flush=True)
                    raise SystemExit
            if h < 4:
                for t in balanced_neighbors(r):
                    if t not in seen:
                        seen.add(t)
                        queue.append(t)
    tot.update(stats)
    print("L",L,"visited",stats["visited"],"H2=5,6",stats[5],stats[6],
          "examples",examples if L <= 8 or L % 8 == 0 else "", flush=True)
    if monotonic()-begin > 175:
        break
print("TOTAL",dict(tot),"through L",L)
```
