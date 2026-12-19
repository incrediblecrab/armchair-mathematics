```python
from collections import Counter
import numpy as np

def gray(t):
    return t ^ (t >> 1)

def matrices(digits):
    # Trailing zero digits cannot be the first place a rank falls below T.
    digits = digits.rstrip("0")
    forbidden = []
    word, prev = "", 0
    for ch in digits:
        bit = int(ch)
        if bit:
            forbidden.append(word + str(prev))  # next rank digit 0
        word += str(prev ^ bit)
        prev = bit

    forbidden = tuple(forbidden)
    states = [word[:j] for j in range(max(1, len(word)))]
    shape = (len(states), len(states))
    U, S = np.zeros(shape, dtype=np.int64), np.zeros(shape, dtype=np.int64)
    for i, p in enumerate(states):
        for b in (0, 1):
            v = p + str(b)
            if v.endswith(forbidden):
                continue
            j = next(j for j in reversed(range(len(states))) if v.endswith(states[j]))
            U[i, j] += 1
            S[i, j] += 1 - 2*b
    return U, S

def prefix(n, t, mats):
    # Returns (number of necklaces with C < t, their signed sum).
    total = ((1 << n) - 2)//n + 2
    ones_rank = int(("10"*n)[:n], 2)
    zero_in, one_in = int(t == 0), int(t <= ones_rank)
    tails = []
    for A, c in zip(mats, (zero_in + one_in, zero_in - one_in)):
        # Absolute path counts per entry and absolute closed-path trace
        # are at most 2**n, so int64 is exact at both tested lengths.
        tr = int(np.linalg.matrix_power(A, n).trace())
        h, rem = divmod(tr + (n-1)*c, n)
        assert rem == 0
        tails.append(h)
    return total - tails[0], -tails[1]

# Check both strict-prefix counts against literal BRGC first occurrences,
# at every threshold of a small odd prime length, including constant endpoints.
n = 7
seen = set()
count = signed = 0
for t in range(1 << n):
    assert prefix(n, t, matrices(f"{t:0{n}b}")) == (count, signed)
    w = f"{gray(t):0{n}b}"
    key = min(w[j:] + w[:j] for j in range(n))
    if key not in seen:
        seen.add(key)
        count += 1
        signed += (-1)**w.count("1")
assert signed == 0

rows = {53: [], 61: []}
for a in range(1 << 12):
    mats = matrices(f"{a:013b}")
    for n in rows:
        t = a << (n-13)
        m, s = prefix(n, t, mats)
        assert (m-s) % 2 == 0
        if rows[n]:
            assert m >= rows[n][-1][0]
        rows[n].append((m, s))

for n, data in rows.items():
    hist = Counter(s for m, s in data)
    bad = [(a, a << (n-13), m, s) for a, (m, s) in enumerate(data) if s not in (0, 1)]
    print("n =", n, "thresholds =", len(data), "distinct prefix lengths =", len(set(m for m,s in data)))
    print("signed sum : number of thresholds =", sorted(hist.items()))
    print("bad count =", len(bad), "first bad (a,T,prefix length,signed sum) =", bad[:1])
    print("sample (a,prefix length,signed sum) =", [(a, *data[a]) for a in (0, 1, 512, 2048, 2730, 4095)])
```
