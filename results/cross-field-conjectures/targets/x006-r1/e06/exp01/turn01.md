```python
from itertools import product, permutations
from functools import lru_cache
import random
import numpy as np

# A column entry is 0, +/-1 (low tier), or +/-2 (high tier).
cols = [tuple(s*x for x in c) for s in (1, -1)
        for c in product(range(3), repeat=3) if any(c)]
assert len(cols) == 52

# A frontier is (r,F). r encodes the six residues in base 3.
# Bit b of F denotes the state whose negative coordinates are the bits of b.
P = np.array([3**j for j in range(6)])
B = np.array([2**j for j in range(6)])
def legal(d):
    return ((abs(d) <= 2).all(axis=1) &
            ~((d[:, ::2] == 2) & (d[:, 1::2] == 2)).any(axis=1))

D = np.array(list(product(range(-2, 3), repeat=6)), dtype=np.int16)
D = D[legal(D)]
rr = (D % 3) @ P
bb = (D < 0) @ B
res = (np.arange(729)[:, None] // P) % 3
next_r, next_f = [], []
for c in cols:
    table = np.zeros((729, 64), dtype=np.uint64)
    for a in range(3):
        delta = np.zeros(6, dtype=np.int16)
        for i, x in enumerate(c):
            if x:
                delta[2*i+abs(x)-1] = (1 if x > 0 else -1)*(1-3*(i == a))
        e = D + delta
        ok = legal(e)
        dest = ((e[ok] < 0) @ B).astype(np.uint64)
        table[rr[ok], bb[ok]] |= np.uint64(1) << dest
    next_r.append((((res + delta) % 3) @ P).tolist())
    next_f.append(table.tolist())

# Symmetries preserve this rounding test, including independent tier exchanges
# in each row. Keep the actual unpermuted word at every search node.
orders = [tuple(2*i+(j^s[i]) for i in p for j in range(2))
          for p in permutations(range(3)) for s in product(range(2), repeat=3)]
rp = np.array([res[:, q] @ P for q in orders])
minr = rp.min(axis=0).tolist()
syms = [np.flatnonzero(rp[:, r] == minr[r]).tolist() for r in range(729)]
bits = (np.arange(64)[:, None] // B) % 2
perm_bit = [[1 << int(z) for z in bits[:, q] @ B] for q in orders]

@lru_cache(maxsize=60000)
def indices(f):
    out = []
    while f:
        b = f & -f
        out.append(b.bit_length()-1)
        f -= b
    return tuple(out)

@lru_cache(maxsize=120000)
def canonical(r, f):
    I = indices(f)
    return minr[r], min(sum(perm_bit[g][b] for b in I) for g in syms[r])

def run():
    rng = random.Random(261123782)
    beam = [(0, 1, ())]
    known = {0: [1]}
    for depth in range(1, 21):
        candidates = {}
        for r, f, w in beam:
            source = indices(f)
            for j in range(52):
                h = 0
                table = next_f[j][r]
                for b in source:
                    h |= table[b]
                if not h:
                    word = [cols[k] for k in w+(j,)]
                    print("EMPTY at depth", depth, "columns", word)
                    # Independent, uncompressed replay of the exact obstruction.
                    S = {(0,)*6}
                    counts = [len(S)]
                    for c in word:
                        T = set()
                        for d in S:
                            for a in range(3):
                                e = list(d)
                                for i, x in enumerate(c):
                                    if x:
                                        e[2*i+abs(x)-1] += (1 if x > 0 else -1)*(1-3*(i == a))
                                if max(map(abs,e)) <= 2 and (2,2) not in zip(e[::2],e[1::2]):
                                    T.add(tuple(e))
                        S = T
                        counts.append(len(S))
                    assert not S
                    print("exact prefix frontier sizes", counts)
                    return
                nr = next_r[j][r]
                key = canonical(nr, h)
                if key in candidates:
                    continue
                kr, kf = key
                if any(old & kf == old for old in known.get(kr, ())):
                    continue
                candidates[key] = (nr, h, w+(j,))
        if not candidates:
            print("CLOSED" if not truncated else "retained beam exhausted")
            return
        kept = []
        by_r = {}
        for key in sorted(candidates, key=lambda k: k[1].bit_count()):
            r, f = key
            small = by_r.setdefault(r, [])
            if any(g & f == g for g in small):
                continue
            small.append(f)
            kept.append(key)
        # Sparse frontiers with several nonintegral coordinates are promising.
        rng.shuffle(kept)
        kept.sort(key=lambda k: (k[1].bit_count() /
                                 (1 + int(np.count_nonzero(res[k[0]])))**1.5))
        if depth == 1:
            truncated = False
        if len(kept) > 500:
            truncated = True
            kept = kept[:425] + rng.sample(kept[425:], 75)
        beam = [candidates[k] for k in kept]
        for r, f in kept:
            known[r] = [g for g in known.get(r, ()) if g & f != f] + [f]
        print("depth", depth, "new", len(candidates), "expanded next", len(beam),
              "min states", min(h.bit_count() for _,h,_ in beam), flush=True)
    print("depth cap reached without closure")
run()
```
