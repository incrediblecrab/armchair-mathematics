```python
from collections import Counter

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def search(N):
    full = (1 << N) - 1
    odd = sum(1 << j for j in range(1, N, 2))
    def shift(a, d):
        d %= N
        return ((a << d) & full) | (a >> (N - d))
    def witness(a):
        for x in bits(a):
            if (a >> (2*x % N)) & (a >> (3*x % N)) & 1:
                return x, x, x
        for x in bits(a):
            q = a & shift(a, -x)
            for y in bits(q):
                z = q & shift(q, -y)
                if z:
                    return x, y, (z & -z).bit_length() - 1
        return None

    # In the ux coordinate, multiplication by a unit permutes the mod-8 classes.
    middle = [j for j in range(N) if N < 3*j < 2*N]
    budget = len(middle) - (7*N//24 + 1)
    options = []
    for r in range(8):
        v = [j for j in middle if j % 8 == r]
        row = []
        for deleted in range(min(len(v), budget) + 1):
            for left in range(deleted + 1 if deleted < len(v) else 1):
                right = deleted-left
                keep = v[left:len(v)-right]
                row.append((deleted, sum(1 << j for j in keep)))
        options.append(row)
    def intervals(r, remaining, p):
        if r == 8:
            yield p
        else:
            for d, m in options[r]:
                if d > remaining:
                    break
                yield from intervals(r+1, remaining-d, p | m)

    counts = Counter()
    example = None
    survivors = []
    for p in intervals(0, budget, 0):
        k = p.bit_count()
        for u in bits(p & odd):
            counts["normalized"] += 1
            if p & (shift(p, u) | shift(p, 2*u)):
                continue
            counts["spaced"] += 1
            core = p | shift(p, u)
            allowed = odd & ~(shift(p, -u) | core | shift(p, 2*u))
            low = max(0, 5*N//8+1-2*k, 5*N//16+1-k)
            high = min(allowed.bit_count(), (N-1)//3-k)
            if low > high:
                continue
            counts["size_and_window_possible"] += 1
            w = witness(core)
            if w is None:
                counts["cube_free_core"] += 1
                if len(survivors) < 3:
                    survivors.append((u, list(bits(p)), low, high, list(bits(allowed))))
                continue
            counts["repeated_witness" if len(set(w)) == 1 else "other_witness"] += 1
            if example is None:
                x,y,z = w
                sums = [t % N for t in (x,y,z,x+y,x+z,y+z,x+y+z)]
                assert all((core >> t) & 1 for t in sums)
                example = dict(u=u, P_in_ux=list(bits(p)),
                               singleton_range=(low,high), seven_sums_in_ux=sums)
    print("N =", N, dict(counts), "example =", example, "survivors =", survivors, flush=True)

for N in (8,16,32,64,128):
    search(N)
```
