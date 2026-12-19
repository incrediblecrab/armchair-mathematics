```python
from collections import Counter, defaultdict
from functools import lru_cache

p = 23

@lru_cache(None)
def parts(total, cap):
    if total == 0:
        return ((),)
    return tuple((w,) + rest
                 for w in range(min(total, cap), 0, -1)
                 for rest in parts(total - w, w))

def profiles(total, q, m):
    # Rays are unordered; fibers on each ray are unordered.
    options = sorted((a, ws) for a in range(1, total - q + 2)
                     for ws in parts(a, m))
    def visit(left, k, start, chosen):
        if k == 0:
            if left == 0:
                yield chosen
            return
        for j in range(start, len(options)):
            a, ws = options[j]
            if k * a > left:
                break
            if k == 1 and a != left:
                continue
            yield from visit(left - a, k - 1, j, chosen + (ws,))
    yield from visit(total, q, 0, ())

def charges(m, W):
    q = len(W)
    A = tuple(map(sum, W))
    M = tuple(ws[0] for ws in W)
    n = 1 + sum(map(len, W))
    ray = tuple(max(m + b - 1, (m + a + 2)//2) for a, b in zip(A, M))
    inside = 1 + sum(ray)
    outside_n = max(0, (n + 4)//2 - q)
    basic = inside + max(outside_n, max(a - (q-2)*b for a, b in zip(A, M)))
    if basic > p:
        return basic, basic, basic

    # Lower bounds on the sorted multiplicities of directions outside the rays.
    # From a maximum fiber on ray j, chords to distinct fibers on ray i
    # have distinct projected directions. At most q-2 of them can be hidden.
    ranks = [0] * (p + 1 - q)
    def merge(values):
        for k, v in enumerate(values):
            ranks[k] = max(ranks[k], v)
    merge([1] * outside_n)
    for i, ws in enumerate(W):
        b = max(M[:i] + M[i+1:])
        merge([w + b - 1 for w in ws[q-2:]])

    # Apply the projected planar bound also to each fiber-weight threshold.
    for t in range(2, m + 1):
        if sum(b >= t for b in M) >= 2:
            nt = 1 + sum(w >= t for ws in W for w in ws)
            merge([2*t - 1] * max(0, (nt + 4)//2 - q))
    ranked = max(basic, inside + sum(ranks))

    # From one exterior fiber to the origin and all fibers of ray i,
    # none of the 1+r_i projected directions coincide or lie on ray i.
    slice_bound = max(1 + ray[i] + m + A[i] +
                      (1 + len(ws)) * (max(M[:i] + M[i+1:]) - 1)
                      for i, ws in enumerate(W))
    return basic, ranked, max(ranked, slice_bound)

print("q=2 minimum from two planar charges and exterior chords:",
      min(1 + (m+a+2)//2 + (m+b+2)//2 + max(a,b)
          for m in range(3, p-1) for a in range(1, p-m)
          for b in [p-m-a]))

survivors = []
stats = defaultdict(Counter)
for m in range(3, (p-1)//3 + 1):
    for q in range(3, (p-1)//m + 1):
        s = stats[m,q]
        for W in profiles(p-m, q, m):
            s["all"] += 1
            base, ranked, final = charges(m, W)
            if base <= p:
                s["basic"] += 1
            if ranked <= p:
                s["ranked"] += 1
            if final <= p:
                s["final"] += 1
                survivors.append((m, W, final))
print("(m,q): all / stated profile bound / ranked exterior bound / exterior-fiber slice bound")
for k, s in sorted(stats.items()):
    print(k, *(s[x] for x in ("all", "basic", "ranked", "final")))
print("Final survivors by (m,q,remaining budget):",
      sorted(Counter((m,len(W),p-d) for m,W,d in survivors).items()))
print("Surviving unordered profiles:", len(survivors))
if len(survivors) <= 100:
    for m, W, d in survivors:
        print(m, W, d)
else:
    for k in sorted(stats):
        sample = [(W,d) for m,W,d in survivors if (m,len(W)) == k]
        if sample:
            print("examples", k, sample[:3])
```
