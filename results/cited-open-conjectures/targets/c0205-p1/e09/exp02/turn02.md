```python
from collections import Counter
from functools import reduce
from operator import or_
from random import Random
from math import exp

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def transpose(r):
    c = [0] * len(r)
    for i, a in enumerate(r):
        for j in bits(a):
            c[j] |= 1 << i
    return c

def tables(m):
    f = (1 << m) - 1
    down = [1] * (f + 1)
    valid = 0
    base = [0] * m.bit_length()
    for s in range(1, f + 1):
        b = s & -s
        down[s] = down[s ^ b] | (down[s ^ b] << b)
        d = m - 2 - s.bit_count()
        if d >= 0:
            z = 1 << s
            valid |= z
            for k in bits(d):
                base[k] |= z
    return f, down, valid, base, [valid & ~down[f ^ (1 << i)] for i in range(m)]

def decrement(p, z):
    for k, x in enumerate(p):
        if not z:
            return
        p[k] ^= z
        z &= ~x
    assert not z

def minimize(r, parent, rng, data):
    # Equivalent order on K: delete absent edges first, then the shuffled
    # list. The intermediate graph contains the entire 2-extendable parent.
    m = len(r)
    f, down, valid, base, incl = data
    c = transpose(r)
    p = base.copy()
    for col in c:
        decrement(p, valid & down[f ^ col])
    tight = valid & ~reduce(or_, p)
    E = [(i, j) for i in range(m) if r[i].bit_count() > 3
         for j in bits(r[i]) if c[j].bit_count() > 3]
    rng.shuffle(E)
    if rng.random() < 0.8:
        E.sort(key=lambda e: not (parent[e[0]] >> e[1] & 1))
    for i, j in E:
        if min(r[i].bit_count(), c[j].bit_count()) == 3:
            continue
        post = c[j] ^ (1 << i)
        lost = incl[i] & down[f ^ post]
        if tight & lost:
            continue
        c[j] = post
        r[i] ^= 1 << j
        decrement(p, lost)
        tight = valid & ~reduce(or_, p)
    return tuple(r), c

def matching(r):
    owner = [-1] * len(r)
    def aug(i):
        nonlocal seen
        for j in bits(r[i]):
            b = 1 << j
            if seen & b:
                continue
            seen |= b
            if owner[j] < 0 or aug(owner[j]):
                owner[j] = i
                return True
        return False
    for i in range(len(r)):
        seen = 0
        aug(i)
    return sum(i >= 0 for i in owner)

def evaluate(r, c):
    highcols = sum(1 << j for j in range(len(r)) if c[j].bit_count() > 3)
    h = highcols.bit_count() + sum(a.bit_count() > 3 for a in r)
    nu = matching([a if a.bit_count() > 3 else a & highcols for a in r])
    assert nu <= min(h, len(r) - 1)
    return nu, h, sum(a.bit_count() for a in r)

def direct(r):
    n = len(r)
    unions = [0] * (1 << n)
    for s in range(1, 1 << n):
        b = s & -s
        unions[s] = unions[s ^ b] | r[b.bit_length() - 1]
        if s.bit_count() <= n - 2 and unions[s].bit_count() < s.bit_count() + 2:
            return False
    return True

def audit(r):
    assert direct(r)
    for i, a in enumerate(r):
        for j in bits(a):
            g = list(r)
            g[i] ^= 1 << j
            assert not direct(g)

starts = {
    10: [(720,834,928,41,178,7,76,25,13,261),
         (480,432,658,76,610,25,261,13,517,11)],
    11: [(19,1176,515,1440,880,1089,904,14,69,7,37),
         (1336,1554,778,769,76,67,193,52,1156,133,224)]
}
for m in (10, 11):
    rng = Random(378100 + m)
    data = tables(m)
    f = (1 << m) - 1
    hist = Counter()
    best = (-1, -1, -1)
    bestrows = None
    cover = 0
    maxhigh = 0
    hits = []
    archive = list(starts[m])
    for island in range(40):
        if island % 4 == 3:
            cur, _ = minimize([f] * m, [f] * m, rng, data)
        else:
            cur = rng.choice(archive)
        cn = evaluate(cur, transpose(cur))
        w = rng.choice([(1, 0.35, 0.14), (0.4, 1, 0.10), (1, 0.2, 0.55)])
        def score(t):
            return sum(a*b for a,b in zip(w,t))
        local, ln = cur, cn
        for step in range(3000):
            if step and step % 250 == 0:
                cur, cn = local, ln
            g = list(cur)
            count = rng.choice((2,3,3,4,5,6,8,11,16,24))
            for _ in range(count):
                i, j = divmod(rng.randrange(m*m), m)
                g[i] |= 1 << j
            if tuple(g) == cur:
                continue
            r, c = minimize(g, cur, rng, data)
            v = evaluate(r, c)
            hist[v[0]] += 1
            cover += v[1] >= m - 1
            maxhigh = max(maxhigh, v[1])
            if v > best:
                best, bestrows = v, r
            if v[0] == m - 1 and r not in hits:
                audit(r)
                hits.append(r)
                print("PASS", m, island, step, v, r, flush=True)
                if len(hits) == 2:
                    break
            if score(v) >= score(ln):
                local, ln = r, v
            diff = score(v) - score(cn)
            temp = 0.08 + 0.9 * (1 - (step % 250)/250)**2
            if diff >= 0 or rng.random() < exp(diff / temp):
                cur, cn = r, v
        if local not in archive:
            archive.append(local)
        if len(hits) == 2:
            break
    audit(bestrows)
    print("m", m, "generated", sum(hist.values()), "nu_hist", sorted(hist.items()),
          "cover_pass", cover, "max_high", maxhigh,
          "best_(nu,high,edges)", best, "best_rows", bestrows, "hits", hits, flush=True)
```
