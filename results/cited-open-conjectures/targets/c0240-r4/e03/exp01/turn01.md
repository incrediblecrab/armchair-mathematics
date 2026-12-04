```python
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import comb, gcd
from random import Random

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def subsets(m):
    x = m
    while True:
        yield x
        if not x:
            return
        x = (x - 1) & m

def rot(m, t, n):
    return ((m << t) | (m >> (n - t))) & ((1 << n) - 1)

def representatives(n):
    seen = set()
    for d in combinations(range(n), 6):
        D = sum(1 << i for i in d)
        if D in seen:
            continue
        orbit = set()
        for a in range(1, n):
            if gcd(a, n) == 1:
                h = sum(1 << ((a*i) % n) for i in d)
                orbit.update(rot(h, t, n) for t in range(n))
        assert orbit.isdisjoint(seen)
        seen.update(orbit)
        yield D, len(orbit)
    assert len(seen) == comb(n, 6)

@lru_cache(None)
def extend(span, v):
    return span | sum(1 << (x ^ v) for x in bits(span))

def verify_matrix(cols, translates):
    for T in translates:
        sums = {0}
        for i in bits(T):
            sums |= {s ^ cols[i] for s in sums}
        assert len(sums) == 64

def matrix(n, D, translates):
    rng = Random((n << 24) + D)
    incidence = [[j for j,T in enumerate(translates) if T >> i & 1]
                 for i in range(n)]
    base = list(bits(D))
    rest = [i for i in range(n) if not (D >> i & 1)]
    full = (1 << 64) - 1
    for _ in range(16):
        rng.shuffle(rest)
        cols = [0]*n
        spans = [1]*len(translates)
        for k,i in enumerate(base + rest):
            if k < 6:
                v = 1 << k
            else:
                forbidden = 0
                for j in incidence[i]:
                    forbidden |= spans[j]
                choices = full ^ forbidden
                if not choices:
                    break
                v = rng.choice(tuple(bits(choices)))
            cols[i] = v
            for j in incidence[i]:
                spans[j] = extend(spans[j], v)
        else:
            verify_matrix(cols, translates)
            return cols
    return None

def weighted_clique(profiles, weight, need, stats):
    p = sorted(profiles, key=lambda w: (-weight[w], w))
    adj = [sum(1 << j for j,u in enumerate(p) if i != j and u & w)
           for i,w in enumerate(p)]
    def search(P, k):
        stats["nodes"] += 1
        if k <= 0:
            return []
        order, bound = [], []
        left, total = P, 0
        while left:
            avail, largest = left, 0
            while avail:
                b = avail & -avail
                i = b.bit_length() - 1
                left ^= b
                avail = (avail ^ b) & ~adj[i]
                largest = max(largest, weight[p[i]])
                order.append(i)
                bound.append(total + largest)
            total += largest
        for j in range(len(order)-1, -1, -1):
            if bound[j] < k:
                return None
            i = order[j]
            tail = search(P & adj[i], k - weight[p[i]])
            if tail is not None:
                return [p[i]] + tail
            P ^= 1 << i
        return None
    return search((1 << len(p)) - 1, need)

def fallback(n, D, ts, stats):
    W = defaultdict(int)
    for t,T in enumerate(ts):
        for x in subsets(T):
            W[x] |= 1 << t
    groups = defaultdict(list)
    for x,w in W.items():
        groups[w].append(x)
    weight = {w:len(xs) for w,xs in groups.items()}

    # Rotate a minimum-witness anchor into D. Equal witness masks are
    # interchangeable and can all be included at once.
    for a in sorted({W[x] for x in subsets(D)}):
        r = a.bit_count()
        if r == 1:
            continue
        stats["anchors"] += 1
        others = [w for w in groups if w != a and w & a and w.bit_count() >= r]
        count = weight[a] + sum(weight[w] for w in others)
        stats["max_candidates"] = max(stats["max_candidates"], count)
        if count < 65:
            continue
        stats["clique_calls"] += 1
        clique = weighted_clique(others, weight, 65-weight[a], stats)
        if clique is not None:
            holes = {x for w in [a]+clique for x in groups[w]}
            maximal = sorted(x for x in holes
                             if not any(x != y and (x & y) == x for y in holes))
            closure = {z for x in maximal for z in subsets(x)}
            assert holes <= closure and len(closure) > 64
            shifts = [[next(t for t in range(n)
                            if ((x | y) & ~rot(D,t,n)) == 0)
                       for y in maximal[i:]] for i,x in enumerate(maximal)]
            print("WIN n,D:", n, list(bits(D)), "maximal holes:",
                  [list(bits(x)) for x in maximal], "downclosure:", len(closure),
                  "upper-triangular covering shifts incl diagonal:", shifts, flush=True)
            return True
    return False

def run():
    grand = Counter()
    for n in [14,21,12,13,15,16,17,18,19,20,22,23]:
        s = Counter()
        digest = sha256()
        example = None
        for D, orbit in representatives(n):
            s["classes"] += 1
            s["objects"] += orbit
            # The distinct rotations occur in shift order 0,...,period-1.
            ts = list(dict.fromkeys(rot(D,t,n) for t in range(n)))
            cols = matrix(n, D, ts)
            if cols is not None:
                s["matrix_classes"] += 1
                if example is None and len(ts) == n and D != 63:
                    example = (list(bits(D)), cols)
            else:
                s["fallback_classes"] += 1
                if fallback(n, D, ts, s):
                    return
            digest.update(f"{D}:{cols}\n".encode())
        assert s["objects"] == comb(n,6)
        assert s["matrix_classes"] + s["fallback_classes"] == s["classes"]
        print("n", n, dict(s), "maximum 64", "matrix-log SHA256",
              digest.hexdigest(), flush=True)
        if n in (14,21):
            print("example D, verified GF(2)^6 columns:", example, flush=True)
        for k,v in s.items():
            if k == "max_candidates":
                grand[k] = max(grand[k],v)
            else:
                grand[k] += v
    print("ALL COMPLETE", dict(grand), flush=True)

run()
```
