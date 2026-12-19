```python
from itertools import combinations_with_replacement, product
from collections import Counter

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def mask(items):
    return sum(1 << i for i in set(items))

rim = [mask(((i - 1) % 6, (i + 1) % 6)) for i in range(6)]

def extension(types, edges=()):
    A = rim[:] + list(types)
    for j, t in enumerate(types, 6):
        for i in bits(t):
            A[i] |= 1 << j
    for i, j in edges:
        A[6 + i] |= 1 << (6 + j)
        A[6 + j] |= 1 << (6 + i)
    return A

def has_p6(A):
    def extend(v, free, length):
        if length == 6:
            return True
        # Later vertices cannot touch v; only the immediate successor can.
        return any(extend(w, free & ~A[v], length + 1)
                   for w in bits(free & A[v]))
    full = (1 << len(A)) - 1
    return any(extend(v, full ^ (1 << v), 1) for v in range(len(A)))

types = [t for t in range(1, 64) if not has_p6(extension([t]))]
labels = [f"r{i}" for i in range(6)] + [f"T{t:02x}" for t in types]
n = len(labels)
R = [1 << i for i in range(n)]  # Pass, even without a distinct same-type neighbor.
for i in range(6):
    R[i] |= rim[i]
for j, t in enumerate(types, 6):
    R[j] |= t
    for i in bits(t):
        R[i] |= 1 << j

distinct_pairs = same_type_pairs = 0
for j, t in enumerate(types, 6):
    for h in range(j, n):
        if not has_p6(extension([t, types[h - 6]], [(0, 1)])):
            R[j] |= 1 << h
            R[h] |= 1 << j
            if j == h:
                same_type_pairs += 1
            else:
                distinct_pairs += 1

assert all(bool(R[i] & (1 << j)) == bool(R[j] & (1 << i))
           for i in range(n) for j in range(n))
C = list(combinations_with_replacement(range(6), 3))
index = {c: i for i, c in enumerate(C)}
M = [sorted({index[tuple(sorted(d))]
             for d in product(*(bits(rim[v] | (1 << v)) for v in c))})
     for c in C]
full = (1 << n) - 1
# S[h][i]: starts at cop turn that survive h cop turns against optimal play.
# A cop may leave the rim only on the terminal capturing move.
S = [[full & ~(R[a] | R[b] | R[c]) for a, b, c in C]]
print("legal exterior types by size:", sorted(Counter(t.bit_count() for t in types).items()))
print("compatible unordered distinct-type edges:", distinct_pairs,
      "compatible edges between distinct vertices of the same type:", same_type_pairs)
print("cop triples:", len(C), "robber labels:", n)
while True:
    old = S[-1]
    print("survive", len(S), "cop turns:", sum(x.bit_count() for x in old),
          "states across", sum(bool(x) for x in old), "triples")
    can_reply = [mask(r for r in range(n) if R[r] & safe) for safe in old]
    new = old[:]
    for i, moves in enumerate(M):
        for j in moves:
            new[i] &= can_reply[j]
    if new == old:
        break
    S.append(new)

winning = [i for i in range(len(C)) if not S[-1][i]]
if winning:
    worst, i = min((next(h for h, layer in enumerate(S, 1) if not layer[i]), i)
                   for i in winning)
    ranks = [0 if r in C[i] else
             next(h for h, layer in enumerate(S, 1) if not layer[i] & (1 << r))
             for r in range(n)]
    print("winning triples:", len(winning), "best start:", C[i], "worst rank:", worst)
    for h in sorted(set(ranks)):
        print("rank", h, ":", " ".join(labels[r] for r in range(n) if ranks[r] == h))
    for r in bits(S[0][i]):
        h = ranks[r]
        j = next(j for j in M[i] if not (R[r] & S[h - 2][j]))
        print("first move against", labels[r], ":", C[i], "->", C[j])
else:
    print("pair arena evasion; fixed-point safe-start multiplicities:",
          sorted(Counter(x.bit_count() for x in S[-1]).items()))
    for c in [(0, 1, 2), (0, 2, 4), (0, 1, 3)]:
        print(c, "surviving labels:", [labels[r] for r in bits(S[-1][index[c]])])
```
