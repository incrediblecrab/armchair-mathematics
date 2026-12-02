```python
def rotations(w):
    return [w[k:] + w[:k] for k in range(len(w))]

def rank(w):
    r = parity = 0
    for bit in w:
        parity ^= int(bit)
        r = 2*r + parity
    return r

def gray(t):
    return f"{t ^ (t >> 1):08b}"

x, y = "00010001", "00110011"
first = {}
for t in range(256):
    w = gray(t)
    assert rank(w) == t
    first.setdefault(min(rotations(w)), (t, w))

D8 = [pair for pair in first.values() if len(set(pair[1])) > 1]
i = D8.index((rank(x), x))
print("Consecutive entries (1-based position, rank, word):",
      [(j + 1, *D8[j]) for j in (i, i + 1)])
assert D8[i + 1] == (rank(y), y)

print("rank | Gray word | left shift to first occurrence | first word | first rank")
for t in range(rank(x), rank(y) + 1):
    w = gray(t)
    rots = rotations(w)
    k = min(range(8), key=lambda k: rank(rots[k]))
    assert (rank(rots[k]), rots[k]) == first[min(rots)]
    print(t, w, k, rots[k], rank(rots[k]), sep=" | ")

distances = [sum(a != b for a, b in zip(x, z)) for z in rotations(y)]
print("Weights:", x.count("1"), y.count("1"))
print("Distances from x to left shifts 0..7 of y:", distances)

p = next(p for p in range(1, 9) if 8 % p == 0 and x[:p] * (8 // p) == x)
root = x[:p]
print("Predecessor primitive root, exponent, root weight:", root, 8 // p, root.count("1"))
print("Root rotations with prefix-parity ranks:", [(z, rank(z)) for z in rotations(root)])
```
