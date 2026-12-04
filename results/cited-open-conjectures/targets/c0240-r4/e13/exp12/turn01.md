```python
from collections import Counter
from itertools import combinations, product
import numpy as np

def rot(x, j, q):
    j %= q
    return ((x << j) | (x >> (q-j))) & ((1 << q)-1)

def rotation_unions(q):
    p = 1 << q
    a = np.zeros((p, p), dtype=np.uint8)
    for s in range(1, p):
        bit = s & -s
        j = bit.bit_length()-1
        a[s] = a[s ^ bit] | [rot(x, j, q) for x in range(p)]
    return a

def transition_costs(q, a, prev_masks, cur_masks):
    p = 1 << q
    pc = np.array([x.bit_count() for x in range(p)], dtype=np.uint8)
    return pc[a[prev_masks].T[:, None, :] | a[cur_masks].T[None, :, :]].reshape(p*p, -1)

def tables(words, q):
    # A sorted edge multiset records multiplicities. Each input word is
    # already an Euler circuit, so balance and connected support are automatic.
    rep = {}
    for w in words:
        e = tuple(sorted((w[i-1] << q) | w[i] for i in range(len(w))))
        rep.setdefault(e, w)
    return (np.array(list(rep), dtype=np.int32),
            np.array(list(rep.values()), dtype=np.int16))

def summed(cost, edges):
    u = cost[edges[:, 0]].astype(np.int16)
    for i in range(1, edges.shape[1]):
        u += cost[edges[:, i]]
    return u

def shell(seed, q, flips, cols):
    yield seed
    for k in range(1, flips+1):
        for delta in combinations(range(q*len(seed)), k):
            w = list(seed)
            for x in delta:
                w[x//q] ^= 1 << (x%q)
            yield tuple(w)
    for pos in combinations(range(len(seed)), cols):
        for vals in product(range(1 << q), repeat=cols):
            w = list(seed)
            for i, v in zip(pos, vals):
                w[i] = v
            yield tuple(w)

def subsets_or(bits):
    a = [0]
    for b in bits:
        a += [v | b for v in a]
    return a

def direct_sizes(word, q, shifts):
    h = len(word)
    blocks = []
    for dx, dy in shifts:
        blocks.append(sum(rot(int(word[(j-dy)%h]), dx, q) << (j*q)
                          for j in range(h)))
    return np.array([v.bit_count() for v in subsets_or(blocks)])

def fano():
    q = 7
    a = rotation_unions(q)
    lines = [rot(sum(1 << ((-j)%7) for j in (0,1,3)), i, 7)
             for i in range(7)]
    assert all(x & y for x in lines for y in lines)
    coeff = Counter()
    for r, s in enumerate(subsets_or(lines)[1:], 1):
        coeff[s] += 1 if r.bit_count()%2 else -1
    masks = np.array(lines + sorted(set(coeff)-set(lines)))
    co = np.array([coeff[int(m)] for m in masks], dtype=np.int64)
    for h in (2,3,4,5):
        n = q*h
        seed = (127,116) + (0,)*(h-2)
        words = product(range(128), repeat=2) if h == 2 else shell(seed,7,2,1)
        edges, reps = tables(words, q)
        b = np.array([sum(int(z).bit_count() for z in w) for w in reps])
        pw = np.array([1 << j for j in range(n+1)], dtype=np.int64)
        bench = pw[n-b]
        seedidx = next(i for i,w in enumerate(reps) if tuple(w)==seed
                       or sorted((int(w[j-1])<<7)|int(w[j]) for j in range(h))
                       == sorted((seed[j-1]<<7)|seed[j] for j in range(h)))
        stats = Counter()
        for lift in range(128):
            cost = transition_costs(q, a, masks & lift, masks & (127 ^ lift))
            u = summed(cost[:, :7], edges)
            keep = np.flatnonzero(pw[n-u].sum(axis=1) > bench)
            stats["sieve_pass"] += len(keep)
            if not len(keep):
                continue
            full = summed(cost, edges[keep])
            score = pw[n-full] @ co
            eq = score == bench[keep]
            stats["ties_constant" if lift in (0,127) else "ties_mixed"] += int(eq.sum())
            if lift == 0:
                row = np.flatnonzero(keep == seedidx)[0]
                du = direct_sizes(seed, 7, [(i,0) for i in range(7)])
                assert np.array_equal(full[row], du[masks]) and score[row] == bench[seedidx]
                print("Fano seed", h, "individual union sizes", full[row,:7].tolist(),
                      "family", int(score[row]), "benchmark", int(bench[seedidx]))
            wins = np.flatnonzero(score > bench[keep])
            if len(wins):
                k = wins[0]
                w = reps[keep[k]].tolist()
                shifts = [(i,(lift>>i)&1) for i in range(7)]
                du = direct_sizes(w,7,shifts)
                assert np.array_equal(full[k], du[masks])
                print("FANO WIN", h, w, shifts, lines, int(score[k]), int(bench[keep[k]]))
                return True
        print("Fano", h, "transition tables", len(edges), "table/lift tests",
              128*len(edges), dict(stats), flush=True)
    return False

def ten():
    q, m = 5, 7
    seed = tuple(31 if i in (0,1,2,4) else 0 for i in range(m))
    edges, reps = tables(shell(seed,5,3,2), 5)
    masks = np.arange(1024)
    cost = transition_costs(5, rotation_unions(5), masks >> 5, masks & 31)
    n = 5*m
    pw = np.array([1 << j for j in range(n+1)], dtype=np.int64)
    pop = np.array([int(s).bit_count() for s in masks])
    half = masks[(pop==5) & (masks < (1023^masks))]
    from math import comb
    tail = np.array([(-1)**(int(r)-6)*comb(int(r)-1,5) if r>=6 else 0
                     for r in pop], dtype=np.int64)
    stats = Counter()
    best_below = (-1, None)
    for start in range(0,len(edges),160):
        e, ws = edges[start:start+160], reps[start:start+160]
        u = summed(cost, e)
        z = pw[n-u]
        weights = z.copy()
        for i in range(10):
            t = weights.reshape(len(e), -1, 2, 1 << i)
            t[:,:,0,:] -= t[:,:,1,:]
        assert weights.min() >= 0 and np.all(weights.sum(axis=1) == pw[n])
        above = weights[:,pop>5].sum(axis=1)
        assert np.array_equal(above, z @ tail)
        middle = np.maximum(weights[:,half], weights[:,1023^half]).sum(axis=1)
        score = above + middle
        bench = z[:,1]
        stats["ties"] += int((score==bench).sum())
        stats["strict_losses"] += int((score<bench).sum())
        for j in np.flatnonzero(score > bench):
            w = ws[j].tolist()
            shifts = [(i%5,i//5) for i in range(10)]
            assert np.array_equal(u[j], direct_sizes(w,5,shifts))
            print("TEN WIN", w, "strict majority", int(above[j]), "middle", int(middle[j]),
                  "family", int(score[j]), "benchmark", int(bench[j]),
                  "chosen five-masks",
                  np.where(weights[j,half]>=weights[j,1023^half],half,1023^half).tolist())
            return
        if start == 0:
            assert tuple(ws[0]) == seed and np.array_equal(
                u[0], direct_sizes(seed,5,[(i%5,i//5) for i in range(10)]))
            print("Ten seed: strict majority, chosen middle, total, benchmark",
                  *(int(x[0]) for x in (above,middle,score,bench)))
        scaled = score * pw[u[:,1]]
        below = np.flatnonzero(score < bench)
        if len(below):
            j = below[np.argmax(scaled[below])]
            if int(scaled[j]) > best_below[0]:
                best_below = (int(scaled[j]), (ws[j].tolist(), int(above[j]), int(middle[j]),
                                              int(score[j]), int(bench[j])))
    print("Ten transition tables", len(edges), dict(stats),
          "closest strict loss (columns, above, middle, total, benchmark)", best_below[1])

if not fano():
    ten()
```
