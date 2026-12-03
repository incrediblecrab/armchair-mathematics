```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb

p, q = 1_000_000_007, 2
L = [None] + [pow(1 - pow(q, k, p), -1, p) for k in range(1, 61)]

@cache
def W(h, b):
    return sum((-1)**j * comb(b, j) * pow(L[1], b-j, p) * L[h+j]
               for j in range(b+1)) % p

def stable_mod(a):
    f = [1]
    for i in range(1, len(a)+1):
        b = s = 0
        for h in range(1, i+1):
            b += a[i-h] - 1
            s += (-1)**(h-1) * f[i-h] * W(h, b)
        f.append(s % p)
    return f[-1]

# Independent direct count of proper colorings through weight K.
# Digits encode coefficients. At degree j <= K even unrestricted colorings
# number at most binom(60+j-1,j) < 2**bits, so no digit can carry.
K = 30
bits = 60 + K + 1
radix = 1 << bits
modulus = radix**(K+1)
mask = modulus - 1
colors = [radix**c for c in range(K+1)]
color_sum = sum(colors)

@cache
def group_weights(part):
    return tuple((z * pow(color_sum-z, part-1, modulus)) & mask for z in colors)

def stable_digits(a):
    prev, total = [0]*(K+1), 1
    for part in a:
        prev = [((total-old)*g) & mask for old, g in zip(prev, group_weights(part))]
        total = sum(prev)
    return total

def canon(a):
    return min(a, a[::-1])

seen = set()
eligible, trivial, raw = Counter(), Counter(), Counter()
hist = defaultdict(Counter)
products = defaultdict(lambda: 1)
hardest = {}
survivors, unresolved = [], []
orders = set()
for length in (2, 3, 4):
    for w in product(range(1, 6), repeat=length):
        n = 3*sum(w)
        if min(w[0], w[-1]) < 2 or n < 18:
            continue
        eligible[length] += 1
        v = w[:-1] + (w[-1]+w[0],) + w[1:]
        a, b = w+v, v+w
        assert sum(a) == sum(b) == n
        if canon(a) == canon(b):
            trivial[length] += 1
            continue
        raw[length] += 1
        key = tuple(sorted((canon(a), canon(b))))
        if key in seen:
            continue
        seen.add(key)
        orders.add(n)
        x, y = stable_mod(a), stable_mod(b)
        products[length] = products[length]*(x-y) % p
        if x == y:
            survivors.append((w, a, b, x))
        A, B = stable_digits(a), stable_digits(b)
        if A == B:
            unresolved.append((w, a, b))
            continue
        xor = A ^ B
        j = ((xor & -xor).bit_length()-1)//bits
        u, t = (A >> (bits*j)) % radix, (B >> (bits*j)) % radix
        hist[length][j] += 1
        if length not in hardest or j > hardest[length][0]:
            hardest[length] = (j, w, n, a, b, u, t)
        if w == (2, 4):
            assert (j, u, t) == (6, 2, 3)
            print("order-18 control: degree, coefficients, modular evaluations:", j, u, t, x, y)

for length in (2, 3, 4):
    print("length", length, "eligible / trivial / nontrivial words:",
          eligible[length], trivial[length], raw[length])
    print("product of modular differences:", products[length])
    print("first differing stable coefficient degree -> distinct pair count:",
          sorted(hist[length].items()))
    print("latest first difference (degree,w,n,A,B,coeff_A,coeff_B):", hardest.get(length))
print("distinct nonisomorphic pairs:", len(seen), "orders:", sorted(orders))
print("modular survivors:", survivors)
print("agree through weight", K, ":", unresolved)
```
