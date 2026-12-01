```python
from itertools import combinations, product
from fractions import Fraction
from math import comb
import numpy as np

class Ambient:
    def __init__(self, q):
        self.q = q
        self.n = []
        cells = {}
        for k in range(6):
            offset = 0
            for p in combinations(range(5), k):
                free = [(r, c) for r in range(k) for c in range(p[r]+1, 5) if c not in p]
                size = q**len(free)
                U = np.zeros((size, k, 5), dtype=np.int16)
                for r, c in enumerate(p):
                    U[:, r, c] = 1
                ids = np.arange(size, dtype=np.int32)
                for exponent, (r, c) in enumerate(reversed(free)):
                    U[:, r, c] = ids // q**exponent % q
                cells[p] = (offset, free, U)
                offset += size
            self.n.append(offset)
        self.point = {}
        for p in combinations(range(5), 1):
            start, _, U = cells[p]
            self.point.update((tuple(row), start+i) for i, row in enumerate(U[:, 0, :]))

        self.cover = {5: np.arange(self.n[4], dtype=np.int32)[None, :]}
        for k in (2, 3, 4):
            I = np.empty((self.n[k], self.qint(k)), dtype=np.int32)
            for p in combinations(range(5), k):
                start, _, U = cells[p]
                col = 0
                for j in range(k):
                    # RREF hyperplane basis inside U: omit row j, and add
                    # arbitrary multiples of row j to the rows before it.
                    lower_start, free, _ = cells[p[:j]+p[j+1:]]
                    for coeff in product(range(q), repeat=j):
                        idx = np.zeros(len(U), dtype=np.int32)
                        for r, c in free:
                            val = U[:, r + (r >= j), c]
                            if r < j and coeff[r]:
                                val = (val + coeff[r]*U[:, j, c]) % q
                            idx *= q
                            idx += val
                        I[start:start+len(U), col] = lower_start + idx
                        col += 1
                assert col == I.shape[1]
            assert np.all(np.bincount(I.ravel(), minlength=self.n[k-1]) == self.qint(6-k))
            self.cover[k] = I

    def qint(self, k):
        return (self.q**k-1)//(self.q-1)

    def point_id(self, v):
        inv = pow(next(a for a in v if a), -1, self.q)
        return self.point[tuple(a*inv % self.q for a in v)]

    def cover_sum(self, k, v):
        I = self.cover[k]
        out = np.empty(len(I), dtype=np.int64)
        step = max(1, 200000 // I.shape[1])
        for a in range(0, len(I), step):
            out[a:a+step] = v[I[a:a+step]].sum(axis=1, dtype=np.int64)
        return out

    def lift(self, v, i, j):
        if i == 0:
            return np.full(self.n[j], v[0], dtype=np.int64)
        if j == 5:
            return np.array([v.sum(dtype=np.int64)])
        for k in range(i+1, j+1):
            v = self.cover_sum(k, v)
            div = self.qint(k-i)
            if div > 1:
                assert not np.any(v % div)
                v //= div
        return v

    def fibers(self, varying):
        q = self.q
        thin = np.zeros(self.n[1], dtype=bool)
        thin[self.point_id((0,0,0,0,1))] = True
        extra = {b: [] for b in range(1, q)}
        for b, c, z in product(range(1, q), range(q), range(q)):
            y = (varying*b*z + c*c) % q
            thin[self.point_id((z,y,1,b,c))] = True
            if c == b*b % q:
                extra[b].extend(self.point_id((z,w,1,b,c)) for w in range(q) if w != y)
        return thin, extra

    def flats(self, arm, S):
        q = self.q
        thin, extra = arm
        pts = thin.copy()
        for b in S:
            pts[extra[b]] = True
        n = int(pts.sum())
        assert n == 1 + (q-1)*q*q + len(S)*q*(q-1)
        live = [np.array([True]), pts]
        for k in range(2, 6):
            counts = self.cover_sum(k, live[-1])
            if k == 2:
                assert int((counts*(counts-1)).sum()) == n*(n-1)
            # Two distinct spanned hyperplanes span U. Conversely, a basis
            # of U supplies at least two such hyperplanes for k >= 2.
            live.append(counts >= 2)
        assert live[5][0]
        return live

    def gamma(self, live):
        dp = {0: np.ones(1, dtype=np.int64)}
        f = [1]
        for m in range(1, 16):
            k = m.bit_length()
            prev = m ^ (1 << (k-1))
            dp[m] = live[k] * self.lift(dp[prev], prev.bit_length(), k)
            f.append(int(dp[m].sum()))
        h = f.copy()
        for bit in (1, 2, 4, 8):
            for m in range(16):
                if m & bit:
                    h[m] -= h[m ^ bit]
        assert min(h) >= 0
        return h[15], h[14]+h[13]+h[11], h[10]

    def recursive_H(self, live, x):
        # Propositions 4.6 and 4.7, independently of flag h-numbers.
        F = [np.ones(1, dtype=np.int64)]
        for k in range(1, 6):
            a = np.zeros(self.n[k], dtype=np.int64)
            for i in range(k):
                d = k-i
                w = -(-1)**d * sum(x**u for u in range(d+1))
                if w:
                    a += w*self.lift(F[i], i, k)
            F.append(a*live[k])
        return sum((-x)**(5-i)*int(v.sum()) for i, v in enumerate(F))

def mask_orbits(q):
    orbits = {}
    for k in range(q):
        for S in combinations(range(1, q), k):
            rep = min(tuple(sorted(u*b % q for b in S)) for u in range(1, q))
            orbits[rep] = orbits.get(rep, 0) + 1
    assert sum(orbits.values()) == 2**(q-1)
    return orbits

def experiment(q, cases):
    ambient = Ambient(q)
    arms = [ambient.fibers(v) for v in (0, 1)]
    results = []
    print("q =", q, "ambient rank counts", ambient.n, flush=True)
    for S, mult in cases.items():
        pair = []
        for arm in arms:
            live = ambient.flats(arm, S)
            A, B, C = ambient.gamma(live)
            H = (A, 4*A+B, 6*A+2*B+C, 4*A+B, A)
            for x in (-2, -1, 0, 1, 2):
                assert ambient.recursive_H(live, x) == sum(v*x**i for i,v in enumerate(H))
            assert A > 0 and B > 0 and C > 0
            R = Fraction(B*B, 4*A*C)
            pair.append(((A,B,C), R))
        print("S", S, "multiplicity", mult, "control/varying",
              [(g,str(r)) for g,r in pair], "varying lower:", pair[1][1] < pair[0][1], flush=True)
        results.append((S, mult, pair))
    for j, name in enumerate(("control", "varying")):
        S, _, pair = min(results, key=lambda row: row[2][j][1])
        (A,B,C), r = pair[j]
        print(name, "min ratio", str(r), "at", S, "D", B*B-4*A*C)
    for cut in (1, 2, 3, q):
        print("cut", -cut, "max G(-cut)", max(A-cut*B+cut*cut*C
              for _,_,pair in results for (A,B,C),_ in pair))
    return results

base = {q: experiment(q, mask_orbits(q)) for q in (3,5)}
```
