```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
import sympy as sp

x = sp.symbols("x")

def test(p):
    I = sorted({0} | {a*a % p for a in range(1, p)})
    assert I[:3] == [0, 1, 2]
    chords = [[] for _ in range(p)]
    for i, j in combinations(I, 2):
        chords[(i+j) % p].append((i, j))
    print("p =", p, "I =", I)
    print("chords per class (size: frequency):", dict(sorted(Counter(map(len, chords)).items())))
    assert all(len(c) % 2 == 0 for c in chords)

    phi = sp.Poly.from_list([1]*p, x, modulus=2)
    mods = sorted(sum((int(f.nth(k)) % 2) << k for k in range(f.degree()+1))
                  for f, _ in phi.factor_list()[1])
    for modulus in mods:
        degree = modulus.bit_length()-1
        def mul(a, b):
            out = 0
            while b:
                if b & 1:
                    out ^= a
                b >>= 1
                a <<= 1
                if a >> degree:
                    a ^= modulus
            return out

        @lru_cache(None)
        def inv(a):
            assert a
            b, n, v = a, (1 << degree)-2, 1
            while n:
                if n & 1:
                    v = mul(v, b)
                b = mul(b, b)
                n >>= 1
            assert mul(a, v) == 1
            return v

        z = [1]
        for _ in range(p):
            z.append(mul(z[-1], 2))
        assert z[p] == 1 and len(set(z[:p])) == p

        free = I[3:]
        M, labels = [], []
        for s, edges in enumerate(chords):
            if not edges:
                continue
            row = dict.fromkeys(I, 0)
            for i, j in edges:
                c = inv(z[j] ^ z[i])
                row[i] ^= c
                row[j] ^= c
            for values in ([1]*len(I), [z[i] for i in I], [z[-i % p] for i in I]):
                total = 0
                for i, v in zip(I, values):
                    total ^= mul(row[i], v)
                assert total == 0
            labels.append(s)
            M.append([row[i] for i in free])

        r, det = 0, 1
        for k in range(len(free)):
            pivot = next((t for t in range(r, len(M)) if M[t][k]), None)
            if pivot is None:
                continue
            M[r], M[pivot] = M[pivot], M[r]
            labels[r], labels[pivot] = labels[pivot], labels[r]
            a = M[r][k]
            det = mul(det, a)
            v = [mul(b, inv(a)) for b in M[r]]
            for t in range(r+1, len(M)):
                b = M[t][k]
                if b:
                    M[t] = [c ^ mul(b, d) for c, d in zip(M[t], v)]
            r += 1
        print("field modulus bits =", hex(modulus), "root = x",
              "rank =", r, "free columns =", len(free))
        if r == len(free):
            print("full minor: sum-class rows =", labels[:r],
                  "site columns =", free, "determinant bits =", hex(det))
            break
    else:
        print("All characteristic-two reductions deficient; pairing branches needed.")

for p in (31, 47):
    test(p)
```
