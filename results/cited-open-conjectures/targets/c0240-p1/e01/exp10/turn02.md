```python
from functools import lru_cache
from random import Random
from time import monotonic

# Seek short, independently checkable certificates for the finite upper
# bounds already computed. A d-bit column per x suffices if the columns
# on every allowed d-element support are independent: XOR of columns then
# distinguishes any two rows whose difference is on that support.
instances = [
    (13, (0, 1, 3, 9), "row"),
    (13, (0, 1, 2, 3, 9), "base +1"),
    (13, (0, 1, 2, 3, 4, 9, 10), "base +3"),
    (12, (0, 3, 6, 9), "row"),
    (12, (0, 1, 2, 3, 4, 6, 8, 9), "base +4"),
]

def translates(q, A):
    return sorted({tuple(sorted((x+u) % q for x in A)) for u in range(q)})

def verify(q, A, v):
    counts = []
    for T in translates(q, A):
        span = {0}
        for i in T:
            span |= {z ^ v[i] for z in span}
        counts.append(len(span))
    assert set(counts) == {1 << len(A)}
    return counts

def find(q, A, seed):
    d = len(A)
    rng = Random(seed)
    blocks = translates(q, A)
    inc = [{b for b, T in enumerate(blocks) if i in T} for i in range(q)]
    inc.extend([set()] * ((1 << d)-1-q))

    @lru_cache(maxsize=50000)
    def deficiency(mask):
        basis = [0]*d
        rank = 0
        while mask:
            f = mask & -mask
            mask ^= f
            x = f.bit_length()-1
            while x:
                k = x.bit_length()-1
                if not basis[k]:
                    basis[k] = x
                    rank += 1
                    break
                x ^= basis[k]
        return d-rank

    end = monotonic()+15
    while monotonic() < end:
        v = list(range(1, 1 << d))
        rng.shuffle(v)
        masks = [sum(1 << v[i] for i in T) for T in blocks]
        score = sum(map(deficiency, masks))
        for step in range(12000):
            if score == 0:
                return v[:q]
            i = rng.randrange(q)
            j = rng.randrange(q) if rng.getrandbits(1) else rng.randrange(q, len(v))
            affected = inc[i] ^ inc[j]
            flip = (1 << v[i]) ^ (1 << v[j])
            delta = sum(deficiency(masks[b]^flip)-deficiency(masks[b])
                        for b in affected)
            accept = (0.32, 0.18, 0.07, 0.025)[step//3000]
            if delta <= 0 or rng.random() < accept**delta:
                score += delta
                v[i], v[j] = v[j], v[i]
                for b in affected:
                    masks[b] ^= flip
    return None

for k, (q, A, name) in enumerate(instances):
    v = ([1 << (x//3) for x in range(q)] if (q, name) == (12, "row")
         else find(q, A, 13012+k))
    if v is not None:
        print(q, name, "columns", v, "verified span sizes", verify(q, A, v),
              flush=True)
    else:
        print(q, name, "no short certificate found; prior exact clique bound stands",
              flush=True)
```
