```python
from itertools import combinations
from functools import lru_cache

def array_counts(k, N):
    # Pack a truncated polynomial into integer digits. Every suffix coefficient
    # is bounded by the unrestricted count using all five positive-size rows.
    bound = [1] + [0] * N
    for s in range(1, N + 1):
        for _ in range(2 if s % 2 else 3):
            for m in range(s, N + 1):
                bound[m] += bound[m - s]
    bits = max(bound).bit_length()
    digit = (1 << bits) - 1
    mask = (1 << (bits * (N + 1))) - 1

    # State (A_t,E_t,U_{t-1},V_{t-1}); the first two entries have
    # already been weighted, except at t=0 where they are boundary labels.
    states = [(a, e, p, v) for p in range(k + 1) for v in range(k - p + 1)
              for a in range(p + 1) for e in range(v + 1)]
    edges = []
    for a, e, p, v in states:
        outgoing = []
        for j, (aa, ee, u, z) in enumerate(states):
            b, d = u - max(a, aa), z - max(e, ee)
            cap = k - max(p, u) - max(v, z)
            if min(b, d, cap) >= 0:
                # Weight excluding C_t is 2t*h + offset.
                h = aa + ee + b + d
                outgoing.append((j, h, h + aa + ee, cap))
        edges.append(outgoing)

    tail = [1] * len(states)  # unique all-zero continuation beyond the cutoff
    for t in range(N // 2, -1, -1):
        s = 2 * t
        choices = [tail]
        if t:
            for c in range(1, min(k, N // s) + 1):
                choices.append([(x + (y << (bits * s))) & mask
                                for x, y in zip(tail, choices[-1])])
        last = len(choices) - 1  # at t=0, C_0 is fixed at zero
        head = []
        for outgoing in edges:
            total = 0
            for j, h, offset, cap in outgoing:
                w = s * h + offset
                if w <= N:
                    total += choices[min(cap, last)][j] << (bits * w)
            head.append(total & mask)
        tail = head

    lookup = dict(zip(states, tail))
    def read(labels):
        a, b, d, e = labels
        x = lookup[a, e, a + b, d + e]
        f = [(x >> (bits * m)) & digit for m in range(N + 1)]
        assert f[0] == 1 and all(v <= u for v, u in zip(f, bound))
        return f
    return read

def recover(f):
    N = len(f) - 1
    logder, proper, exp = ([0] * (N + 1) for _ in range(3))
    for m in range(1, N + 1):
        logder[m] = m*f[m] - sum(logder[j]*f[m-j] for j in range(1, m))
        exp[m], rem = divmod(logder[m] - proper[m], m)
        assert not rem
        for j in range(2*m, N + 1, m):
            proper[j] += m * exp[m]
    return exp

def product(labels, N):
    M = 2 * sum(labels) + 6
    lam = [sum(labels[i:]) for i in (1, 2, 3)]
    block = [2 + int(r % 2 == 0) - 3 * int(r == M) for r in range(1, M + 1)]
    for i, j in combinations(range(3), 2):
        for x in (lam[i]-lam[j]+j-i, lam[i]+lam[j]+5-i-j):
            assert 0 < x < M
            for r in (x, M-x):
                block[r-1] -= 1
    f = [1] + [0] * N
    for s in range(1, N + 1):
        power = block[(s-1) % M]
        for _ in range(abs(power)):
            if power > 0:
                for m in range(s, N + 1):
                    f[m] += f[m-s]
            else:
                for m in range(N, s-1, -1):
                    f[m] -= f[m-s]
    return f

seeds = [(2, 2, 1, 1), (2, 1, 2, 1)]
first_coef, first_shift = [], []
for k in (6, 3, 4, 5):
    M = 2*k + 6
    N = 5*M
    read = array_counts(k, N)
    reps = [(a,b,d,k-a-b-d) for a in range(k+1) for b in range(k-a+1)
            for d in range(k-a-b+1) if (a,b,d,k-a-b-d) <= (k-a-b-d,d,b,a)]
    cases = (seeds + [x for x in reps if x[::-1] not in seeds and x not in seeds]
             if k == 6 else reps)
    assert len(cases) == len(reps)
    blocks = set()
    bad_c = bad_p = 0
    for x in cases:
        f = read(x)
        e = recover(f)
        blocks.add(tuple(e[1:M+1]))
        for r in range(1, N-M+1):
            if e[r] != e[r+M]:
                bad_p += 1
                first_shift.append((r+M, r, x, e[r], e[r+M]))
                break
        rhs = product(x, N)
        for m, (left, right) in enumerate(zip(f, rhs)):
            if left != right:
                bad_c += 1
                first_coef.append((m, x, left, right))
                break
        if x in seeds:
            print("seed", x, "e[1:18] inclusive", e[1:M+1],
                  "counts at 0,18,...,90", f[::M], flush=True)
    print("k, M, N, cases, distinct blocks, positive coefficient checks, shift checks,"
          " cases failing coefficients, cases failing shifts:",
          k, M, N, len(cases), len(blocks), N*len(cases), (N-M)*len(cases),
          bad_c, bad_p, flush=True)
print("first coefficient mismatch (weight, labels, array, RHS):", min(first_coef, default=None))
print("first shift mismatch (later degree, r, labels, e_r, e_{r+M}):", min(first_shift, default=None))
```
