```python
from functools import cache
from itertools import accumulate, combinations, pairwise
from math import comb

p, q = 1_000_000_007, 2
P = [0] + [pow(1 - pow(q, i, p), -1, p) for i in range(1, 73)]
powers = [pow(P[1], i, p) for i in range(73)]

def composition(m, w, S, offset):
    cuts = sorted([0, m*w] + [s*w for s in S] + [j*w + offset for j in range(m)])
    return tuple(y-x for x, y in pairwise(cuts))

@cache
def weights(k, L):
    full = sum((-1)**(k-1+h) * comb(L, h) * P[k+h] * powers[L-h]
               for h in range(L+1)) % p
    no_pendant_cut = (-1)**(k-1+L) * P[k+L] % p
    one_pendant_cut = ((-1)**(k+L-2) * L * P[k+L-1] * P[1]) % p if L else 0
    return full, no_pendant_cut, one_pendant_cut

def evaluate(c):
    prefix = list(accumulate(c, initial=0))
    full, zero, one = [1], [1], [0]
    for j in range(1, len(prefix)):
        f = z = o = 0
        for i in range(j):
            k = j-i
            L = prefix[j]-prefix[i]-k
            wf, wz, wo = weights(k, L)
            f += full[i]*wf
            z += zero[i]*wz
            o += one[i]*wz + zero[i]*wo
        full.append(f % p)
        zero.append(z % p)
        one.append(o % p)
    return full[-1], zero[-1], one[-1]

def canonical(c):
    return min(c, c[::-1])

seen = set()
survivors = []
print("m | tuples | unordered pairs | zero-cut ties | one-pendant-cut ties | full ties | product of full differences mod p")
for m in range(5, 10):
    total = zero_ties = one_ties = full_ties = 0
    product = 1
    before = len(seen)
    for a, b in combinations(range(2, 7), 2):
        w = a+b
        if m*w > 72:
            continue
        for mask in range(1 << (m-1)):
            S = tuple(s for s in range(1, m) if mask & (1 << (s-1)))
            if S == tuple(m-s for s in reversed(S)):
                continue
            A, B = (composition(m, w, S, t) for t in (a, b))
            key = tuple(sorted((canonical(A), canonical(B))))
            assert key[0] != key[1]
            seen.add(key)
            x, z, u = evaluate(A)
            y, zz, v = evaluate(B)
            total += 1
            zero_ties += z == zz
            one_ties += u == v
            product = product * (x-y) % p
            if x == y:
                full_ties += 1
                survivors.append((m, a, b, S))
            if (m, a, b, S) == (5, 2, 3, (1,)):
                print("sample:", A, B, "spine-only:", z, zz,
                      "one pendant cut:", u, v, "full:", x, y)
    assert total == zero_ties
    print(m, total, len(seen)-before, zero_ties, one_ties, full_ties, product, sep=" | ")
print("unordered pairs:", len(seen), "modular survivors:", survivors)
```
