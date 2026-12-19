```python
from itertools import product
from collections import Counter

m = 3446861
D = tuple(i for i in range(27) if m >> i & 1)
H = [tuple((i+t) % 27 for i in D) for t in range(27)]
assert len(set(map(frozenset, H))) == 27
print("D", D, "maximum distinct-host overlap",
      max(len(set(D).intersection(h)) for h in H[1:]))

# Each projected host has three fibers in one residue class modulo 3
# and one in another. The three same-class binary labels span the two
# low bits and their common high label; the outsider adds rank four.
A = [((1 + j % 3) << 2) | (0, 1, 2)[j // 3] for j in range(9)]

# For j=i+3k use the F4 direction e_i + omega^k e_{(i+1) mod 3}.
# Try phases on these directions. The first three phases are fixed;
# success needs only one assignment, not exhaustiveness over labels.
def times_omega(x):
    mul = (0, 2, 3, 1)
    return sum(mul[(x >> s) & 3] << s for s in (0, 2, 4))

def phases(x):
    return (x, times_omega(x), times_omega(times_omega(x)))

base = [(1 << (2*(j % 3))) |
        ((1, 2, 3)[j // 3] << (2*((j+1) % 3))) for j in range(9)]
directions = list(map(phases, base))

def columns(s):
    return [A[j] | (directions[j][(s[j]+r) % 3] << 4)
            for r in range(3) for j in range(9)]

def rank(C, host):
    piv = [0]*10
    for i in host:
        x = C[i]
        while x:
            k = x.bit_length()-1
            if not piv[k]:
                piv[k] = x
                break
            x ^= piv[k]
    return sum(bool(x) for x in piv)

good = []
for tail in product(range(3), repeat=6):
    s = (0, 0, 0) + tail
    C = columns(s)
    if all(rank(C, h) == 10 for h in H[:9]):
        good.append(s)
print("successful normalized phase assignments out of 729:", len(good))
assert good
s = good[0]
C = columns(s)
assert all(C[(i+9) % 27] == (C[i] & 15) | (times_omega(C[i] >> 4) << 4)
           for i in range(27))

# Independent audit by enumerating the image of the entire omission cube.
counts = Counter()
for h in H:
    image = {0}
    for i in h:
        image |= {x ^ C[i] for x in image}
    counts[len(image)] += 1
assert counts == {1024: 27}
print("u=4, v=3; phases", s, "nine packed labels", C[:9])
print("distinct subset XORs : number of translates", dict(counts))
print("combined with turn 1: overlap-heavy affine classes", 7633+1,
      "labeled hosts", sum((3111372, 523665, 28674, 1755)),
      "full host ranks certified", 206091+27, "unresolved", 0)
```
