```python
from random import Random

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    for s in (1, 2, 4, 8, 16, 32):
        x ^= x >> s
    return x

def rotation_ranks(x, n):
    mask = (1 << n) - 1
    for _ in range(n):
        yield rank(x)
        x = ((x << 1) & mask) | (x >> (n - 1))

def experiment(n, k):
    mask = (1 << n) - 1
    top = 1 << (n - 1)
    h = 1 << k
    ones_rank = rank(mask)
    seed = 1000 * n + k
    rng = Random(seed)

    def first(t):
        if t == 0 or t == ones_rank:
            return False
        # The rotated prefix parities are p_1 XOR p_2, ..., p_1 XOR p_n,
        # followed by p_n. Thus the low bit survives each rotation.
        u = t
        low = t & 1
        for _ in range(1, n):
            complement = mask - 1 if u & top else 0
            u = (((u << 1) & mask) ^ complement) | low
            if u < t:
                return False
        return True

    def nearest(start, step):
        for d in range(h):
            t = start + step * d
            if first(t):
                return t
        return None

    blocks = set()
    left_only = right_only = zero = nonzero = unequal = 0
    largest = None
    while len(blocks) < 512:
        x = rng.getrandbits(n)
        if x == 0 or x == mask:
            continue
        r = min(rotation_ranks(x, n))
        c = (r // (2*h)) * (2*h) + h
        if c in blocks:
            continue
        blocks.add(c)
        a, b = nearest(c - 1, -1), nearest(c, 1)
        assert a is not None or b is not None
        if a is None:
            right_only += 1
            continue
        if b is None:
            left_only += 1
            continue

        i, j = c - 1 - a, b - c
        x, y = gray(a), gray(b)
        assert min(rotation_ranks(x, n)) == a
        assert min(rotation_ranks(y, n)) == b
        distance = (x ^ y).bit_count()
        assert (distance == 1) == (i == j)
        if i or j:
            nonzero += 1
        else:
            zero += 1
        example = (i + j, c, i, j)
        if largest is None or example[0] > largest[0]:
            largest = example
        if i == j:
            continue

        unequal += 1
        ds = [(x ^ gray(u)).bit_count() for u in rotation_ranks(y, n)]
        print("HIT", dict(n=n, k=k, c=c, a=a, b=b, i=i, j=j,
                          x=f"{x:0{n}b}", y=f"{y:0{n}b}",
                          distance=distance, necklace_distance=min(ds),
                          minimizing_left_shift=ds.index(min(ds))))
        # Each inclusive range uses the same left shift to exhibit a
        # strictly lower-rank rotation for every intervening rank t.
        runs = []
        for t in range(a + 1, b):
            s = next(s for s, u in enumerate(rotation_ranks(gray(t), n)) if u < t)
            if runs and runs[-1][2] == s:
                runs[-1] = (runs[-1][0], t, s)
            else:
                runs.append((t, t, s))
        print("witness ranges (first_t,last_t,left_shift):", runs, flush=True)

    assert left_only + right_only + zero + nonzero == 512
    print(n, k, seed, left_only, right_only, zero, nonzero, unequal, largest,
          flush=True)

print("n k seed left_only right_only occupied_zero occupied_nonzero unequal "
      "largest_(intervening_ranks,c,i,j)", flush=True)
for n in (41, 43, 47):
    for k in (6, 9, 12):
        experiment(n, k)
```
