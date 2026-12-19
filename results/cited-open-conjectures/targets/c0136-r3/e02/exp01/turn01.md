```python
import itertools
import math
import numpy as np

G = 22

class Field:
    def __init__(self, p, d=5):
        self.p, self.q = p, q = p**d
        self.place = np.array([p**j for j in range(d)], dtype=np.int32)
        digits = (np.arange(q)[:, None] // self.place) % p
        self.shift = np.arange(d, dtype=np.uint64) * np.uint64(12)
        self.pack = (digits.astype(np.uint64) << self.shift).sum(axis=1)
        rng = np.random.default_rng(22000 + p)
        while True:
            c = rng.integers(p, size=d)
            if not c[0]:
                continue
            # Multiplication by t modulo t^d + sum_j c[j]*t^j.
            step = ((np.roll(digits, 1, axis=1)
                     - digits[:, -1:] * c) % p)
            step[:, 0] = (-digits[:, -1] * c[0]) % p
            step = step @ self.place
            orbit, x = [1], int(step[1])
            while x != 1:
                orbit.append(x)
                x = int(step[x])
            if len(orbit) == q - 1:
                break
        self.poly = c.tolist() + [1]
        self.log = np.full(q, 2*(q-1), dtype=np.int32)
        self.log[orbit] = np.arange(q-1)
        self.exp = np.zeros(4*(q-1)+1, dtype=np.int32)
        self.exp[:2*(q-1)] = orbit * 2

    def unpack(self, u):
        u = np.asarray(u, dtype=np.uint64)
        digits = ((u[..., None] >> self.shift) & np.uint64(4095)) % self.p
        return digits.astype(np.int32) @ self.place

    def add(self, a, b):
        return self.unpack(self.pack[a] + self.pack[b])

    def mul(self, a, b):
        return self.exp[self.log[a] + self.log[b]]

    def rowsum(self, a):
        # Each digit sum is at most 512*6 < 4096, so there is no carry.
        v = 0
        for start in range(0, a.shape[1], 512):
            w = self.pack[a[:, start:start+512]].sum(axis=1)
            v = self.add(v, self.unpack(w))
        return v

def screen(K, N, first, seed):
    p, mul, add = K.p, K.mul, K.add
    rng = np.random.default_rng(seed)
    while True:
        xs = rng.choice(K.q-1, N, replace=False).astype(np.int32) + 1
        sums = np.array([0], dtype=np.int32)
        for x in xs:
            sums = np.concatenate((sums, add(sums, x)))
        if np.all(sums[1:] != 0):
            break
    print("p,N,modulus(low to high),inputs(base-p encoded):",
          p, N, K.poly, xs.tolist(), flush=True)

    masks = [np.array([s for s in range(1 << N) if s.bit_count() == k],
                      dtype=np.int32) for k in range(N+1)]
    index = np.empty(1 << N, dtype=np.int32)
    for row in masks:
        index[row] = np.arange(len(row))

    # C[g,S] = sum(S)^2 * (2g+|S|-1)! * F_g(S).
    # In this normalization the unordered split multiplier is
    # sum(S)*binom(2g+|S|-2, 2h+|A|-1); C[0,{i}]=1.
    C, alive, possible = {}, {}, {}
    found = False
    for k in range(1, N+1):
        U = masks[k]
        s = sums[U]
        s2 = mul(s, s)
        s3 = mul(s2, s)
        bits = np.array([[1 << j for j in range(N) if int(u) >> j & 1]
                         for u in U], dtype=np.int32)
        splits = []
        for i in range(1, k//2+1):
            j = k-i
            picks = [a for a in itertools.combinations(range(k), i)
                     if i != j or a[0] == 0]
            A = bits[:, np.array(picks)].sum(axis=2, dtype=np.int32)
            splits.append((i, j, index[A], index[U[:, None] ^ A]))

        for g in range(G+1):
            if (k, g) == (1, 0):
                v = np.ones(len(U), dtype=np.int32)
                poss = True
            else:
                r = 2*g+k-2
                coef = r * pow(12, -1, p) % p
                poss = bool(g and coef and possible[k, g-1])
                v = (mul(coef, mul(s3, C[k, g-1]))
                     if g and coef and alive[k, g-1]
                     else np.zeros(len(U), dtype=np.int32))
                acc = np.zeros(len(U), dtype=np.uint64)
                for i, j, A, B in splits:
                    for h in range(g+1):
                        coef = math.comb(r, 2*h+i-1) % p
                        if not coef:
                            continue
                        poss |= possible[i, h] and possible[j, g-h]
                        if alive[i, h] and alive[j, g-h]:
                            z = K.rowsum(mul(C[i, h][A], C[j, g-h][B]))
                            acc += K.pack[mul(coef, z)]
                v = add(v, mul(s, K.unpack(acc)))
            C[k, g] = v
            alive[k, g] = bool(np.any(v))
            possible[k, g] = poss
            assert poss or not alive[k, g]

        # Independent controls: F_0(S)=sum(S)^(k-3) and
        # F_{1,2}(x,y)=(x^2+xy+y^2)/24.
        check = np.full(len(U), math.factorial(k-1) % p, dtype=np.int32)
        for _ in range(k-1):
            check = mul(check, s)
        assert np.array_equal(C[k, 0], check)
        if k == 2:
            x, y = sums[bits[:, 0]], sums[bits[:, 1]]
            check = mul(mul(s2, pow(4, -1, p)),
                        add(add(mul(x, x), mul(x, y)), mul(y, y)))
            assert np.array_equal(C[k, 1], check)

        if k >= first:
            nz = np.flatnonzero(C[k, G])
            print("n,nonzero evaluations,total,has a scalar-surviving recursion path:",
                  k, len(nz), len(U), possible[k, G], flush=True)
            if len(nz):
                i = int(nz[0])
                u = int(U[i])
                invs2 = K.exp[(K.q-1-int(K.log[s2[i]])) % (K.q-1)]
                print("nonzero B evaluation:",
                      [int(xs[j]) for j in range(N) if u >> j & 1],
                      int(mul(C[k, G][i], invs2)), flush=True)
                found = True
    return found

fields = {p: Field(p) for p in (5, 7)}
hits = [screen(fields[p], n, n, 220000 + p) for p, n in [(5, 7), (7, 6)]]
if not any(hits):
    for p, first, last in [(5, 7, 11), (7, 6, 12)]:
        for trial in range(2):
            if screen(fields[p], last, first, 221000 + 100*trial + p):
                break
```
