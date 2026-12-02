```python
from bisect import bisect_right
from collections import Counter
from itertools import combinations
from math import comb

P = 998244353
ds = range(2, 7)
size, children, index = [], [], {}

def forests(mass, first=0):
    if mass == 0:
        yield ()
        return
    for i in range(first, bisect_right(size, mass)):
        for rest in forests(mass - size[i], i):
            yield (i,) + rest

for n in range(1, 14):
    layer = list(forests(n - 1))
    for f in layer:
        index[f] = len(size)
        children.append(f)
        size.append(n)

counts = Counter(size)
assert [counts[n] for n in range(1, 14)] == [
    1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766, 12486
]
pool = range(bisect_right(size, 7), len(size))

def code(i):
    return "(" + "".join(sorted(code(j) for j in children[i])) + ")"

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] += x*y
    return [v % P for v in c]

def run(q):
    Lz = [0] + [pow((1 - pow(q, j, P)) % P, -1, P) for j in range(1, 33)]
    def L(a):
        assert a[0] == 0
        return sum(x*y for x, y in zip(a, Lz, strict=False)) % P
    def factor(a):
        return [L(a)] + [(-x) % P for x in a[1:]]

    B, S, F = [], [], []
    for f in children:
        a = mul(B[index[f[:-1]]], F[f[-1]]) if f else [0, 1]
        B.append(a)
        S.append(L(a))
        F.append([S[-1]] + [(-x) % P for x in a[1:]])

    invS = {i: pow(S[i], -1, P) for i in pool if S[i]}
    exceptional = [i for i in pool if not S[i]]
    print("q, zero S in pool:", q, len(exceptional))
    ties, moments = {}, {}
    h = [0, 1]
    star8, star11 = index[(0,)*7], index[(0,)*10]
    for d in ds:
        h = [0] + factor(h)
        W = [sum(x*Lz[j+k] for k, x in enumerate(h)) % P for j in range(14)]
        M = {i: sum(x*y for x, y in zip(B[i], W)) % P for i in pool}
        moments[d] = M
        bucket, pairs = {}, set()
        for i in pool:
            if i not in invS:
                continue
            r = M[i]*invS[i] % P
            if r in bucket:
                for j in bucket[r]:
                    if size[i] + size[j] + d >= 21:
                        pairs.add((j, i))
                bucket[r].append(i)
            else:
                bucket[r] = [i]
        # An undefined ratio never eliminates a piece. Keep exactly the
        # vanishing cross-products here; the next point retests them.
        for i in exceptional:
            for j in pool:
                if i != j and size[i]+size[j]+d >= 21:
                    if (S[i]*M[j]-S[j]*M[i]) % P == 0:
                        pairs.add(tuple(sorted((i, j))))
        ties[d] = pairs

        def direct(i, j, leaf_at_i):
            tail = B[j] if leaf_at_i else mul(B[j], F[0])
            for _ in range(d-1):
                tail = [0] + factor(tail)
            root = mul(B[i], factor(tail))
            return L(mul(root, F[0]) if leaf_at_i else root)

        for i,j in pairs | {(star8, star11), (pool.start+2, pool.stop-1)}:
            left, right = direct(i,j,True), direct(i,j,False)
            assert (left-right-S[i]*M[j]+S[j]*M[i]) % P == 0
            if (i,j,d) == (star8,star11,2):
                print("order-21 stars rooted at centers, leaf at 8 vs 11:", left, right)
    return ties, moments, S

t3, _, _ = run(3)
t243, M243, S243 = run(243)
print("rooted counts:", {n: counts[n] for n in range(8,14)})
print("d | eligible unordered distinct pairs | ties at 3 | ties at 243 alone | ties at both | product of squared differences at 243 on ties at 3")
for d in ds:
    total = sum((comb(counts[a],2) if a == b else counts[a]*counts[b])
                for a in range(8,14) for b in range(a,14) if a+b+d >= 21)
    product = 1
    for i,j in sorted(t3[d]):
        v = (S243[i]*M243[d][j] - S243[j]*M243[d][i]) % P
        product = product*v*v % P
        print("q=3 tie:", d, size[i], size[j], code(i), code(j), "full difference at 243:", v)
    both = t3[d] & t243[d]
    print(d, total, len(t3[d]), len(t243[d]), len(both), product)
    for i,j in sorted(both):
        print("needs exact numerator check:", d, code(i), code(j))
```
