```python
from collections import Counter, defaultdict
from time import monotonic

start = monotonic()
forbidden = {4, 12, 20}

# W contains every kernel word as an indexed mask. F lists independent
# positions, so masks supported on F are a transversal of the kernel.
# C[i] is a bitset of the words containing coordinate i.
root = ((0,), (), (), (), ())
def equivalent(A, B):
    _, _, ca, ga, ha = A
    _, _, cb, gb, hb = B
    if len(ga) != len(gb):
        return False
    options = [[j for j, v in enumerate(hb) if v == u] for u in ha]
    order = sorted(range(len(ca)), key=lambda i: len(options[i]))
    def match(d, used, parts):
        if d == len(order):
            return True
        i = order[d]
        seen = set()
        for j in options[i]:
            if (used >> j) & 1 or cb[j] in seen:
                continue
            seen.add(cb[j])
            new = []
            for x, y in parts:
                p, q = x & ca[i], y & cb[j]
                if p.bit_count() != q.bit_count():
                    break
                if p:
                    new.append((p, q))
                if x != p:
                    new.append((x ^ p, y ^ q))
            else:
                if match(d + 1, used | (1 << j), new):
                    return True
        return False
    return match(0, 0, tuple(zip(ga, gb)))

def extend(parents, a, b):
    # Target layout: a pairs followed by b quartets.
    n = a + b
    last = 1 << (n - 1)
    pm = (1 << a) - 1
    bw = [16 * (x & pm).bit_count() + (x >> a).bit_count()
          for x in range(2 * last)]
    bad = [v // 16 + 2 * (v % 16) in forbidden for v in bw]
    buckets = defaultdict(list)

    def insert(W, F, C):
        groups = {}
        for j, x in enumerate(W):
            k = bw[x]
            groups[k] = groups.get(k, 0) | (1 << j)
        keys = sorted(groups)
        G = tuple(groups[k] for k in keys)
        profile = tuple((k, g.bit_count()) for k, g in zip(keys, G))
        H = tuple((int(i >= a), tuple((c & g).bit_count() for g in G))
                  for i, c in enumerate(C))
        bucket = buckets[profile, tuple(sorted(H))]
        obj = (W, F, C, G, H)
        if not any(equivalent(obj, old) for old in bucket):
            bucket.append(obj)

    for idx, (W, F, C, _, _) in enumerate(parents):
        if idx % 8 == 0 and monotonic() - start > 267:
            raise TimeoutError((a, b, idx, len(parents)))
        if len(F) < 6:
            insert(W, F + (n - 1,), C + (0,))
        reps = [0]
        for i in F:
            reps += [x | (1 << i) for x in reps]
        h = len(W)
        full = (1 << h) - 1
        for v in reps:
            p = v | last
            if any(bad[x ^ p] for x in W):
                continue
            newC = tuple(c | ((c ^ (full if (v >> i) & 1 else 0)) << h)
                         for i, c in enumerate(C)) + (full << h,)
            insert(W + tuple(x ^ p for x in W), F, newC)
    return [obj for bucket in buckets.values() for obj in bucket]

def labels(obj):
    W, F, C, _, _ = obj
    fm = sum(1 << i for i in F)
    answer = []
    for i in range(len(C)):
        if i in F:
            answer.append(1 << F.index(i))
        else:
            x = next(w for w in W if (w & ~fm) == 1 << i)
            answer.append(sum(((x >> j) & 1) << k for k, j in enumerate(F)))
    # Independent check on the resulting divided sums.
    for mask in range(1 << len(C)):
        s = 0
        for i, v in enumerate(answer):
            if (mask >> i) & 1:
                s ^= v
        if s == 0:
            assert mask in wordset
    return answer

try:
    pair = [[root]]
    for m in range(1, 12):
        pair.append(extend(pair[-1], m, 0))
    print("Pair-only class counts, m=0..11:", [len(p) for p in pair], flush=True)
    for m in range(11, -1, -1):
        t = (18 - m) // 2
        objs = pair[m]
        path = [len(objs)]
        for b in range(1, t + 1):
            objs = extend(objs, m, b)
            path.append(len(objs))
        print("m,t", m, t, "classes at quartet depths 0..t", path,
              "final counts by codimension", dict(sorted(Counter(
                  len(o[1]) for o in objs).items())), flush=True)
        if objs:
            wordset = set(objs[0][0])
            witness = labels(objs[0])
            assert all((x & ((1 << m) - 1)).bit_count() +
                       2 * (x >> m).bit_count() not in forbidden for x in wordset)
            print("  representative pair | quartet labels:",
                  witness[:m], witness[m:], flush=True)
except TimeoutError as e:
    print("Incomplete next level (pairs, quartets, parents processed, parents total):",
          e.args[0], flush=True)
```
