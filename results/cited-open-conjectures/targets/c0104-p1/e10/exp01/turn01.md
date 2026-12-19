```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, factorial, prod

def quartic(J):
    r = len(J)
    D = comb(r, 2)
    zero = (0,) * r

    def shift(k, i, q):
        return k[:i] + (k[i] + q,) + k[i+1:]

    @cache
    def V(k):
        # Coefficients of (1+b)^D Delta(J+(1-b)k), including at collisions.
        p = [comb(D, d) for d in range(5)]
        for l in range(r):
            for i in range(l):
                u = k[l] - k[i]
                c = J[l] - J[i] + u
                p = [c*p[0]] + [c*p[d] - u*p[d-1] for d in range(1, 5)]
        return p

    @cache
    def spectral(s, k):
        d = 4-s
        v = V(k)
        if s == 0 or d < 2:
            return v[d]
        K = sum(k)
        t = 2*(v[d] - K*v[d-2])
        if d == 3:
            t -= K*v[0]
        for i, ki in enumerate(k):
            if ki:
                w = V(shift(k, i, 1))
                t += 2*ki*w[d-2]
                if d == 3:
                    t += ki*(2*w[0] - V(shift(k, i, 2))[0])
        assert t % 2 == 0
        return t//2

    @cache
    def local(j, H):
        # B_(j-h) y^k = (j-h+k)y^(k+1) - k y^k.
        p = {0: 1}
        for h in reversed(H):
            v = defaultdict(int)
            for k, c in p.items():
                v[k+1] += (j-h+k)*c
                v[k] -= k*c
            p = {k: c for k, c in v.items() if c}
        return tuple(p.items())

    options = [[[(H, local(j, H)) for H in combinations(range(1, j), s)]
                for s in range(5)] for j in J]
    C = defaultdict(int)
    def visit(start, H, k, weight):
        s = len(H)
        C[H] += weight*spectral(s, k)
        if s < 4:
            for i in range(start, r):
                for m in range(1, 5-s):
                    for G, paths in options[i][m]:
                        H1 = tuple(sorted(H+G))
                        for ki, c in paths:
                            visit(i+1, H1, shift(k, i, ki), weight*c)
    visit(0, (), zero, 1)

    base = [1]
    for j in J:
        for h in range(j):
            base = [h*c + v for c, v in zip(base+[0], [0]+base)]
    @cache
    def quotient(H):
        if not H:
            return base
        p = quotient(H[:-1])
        q = [0]*(len(p)-1)
        for t in range(len(q)-1, -1, -1):
            q[t] = p[t+1] - (H[-1]*q[t+1] if t+1 < len(q) else 0)
        assert p[0] == H[-1]*q[0]
        return q

    result = [0]*len(base)
    for H, c in C.items():
        if c:
            for i, z in enumerate(quotient(H)):
                result[i] += c*z
    return C, result

def from_81(J):
    # Independent Leibniz subset DP modulo b^5. Balanced radix digits recover
    # every signed x coefficient since r! (N+1)^S bounds the determinant l1 norm.
    r = len(J)
    N = r-1+J[-1]
    S = comb(r, 2)+sum(J)
    X = 1 << (2 + (factorial(r)*(N+1)**S).bit_length())
    P = [[1, 0, 0, 0, 0]]
    for n in range(1, N+1):
        p = [X, 0, 0, 0, 0]
        for h in range(1, n):
            p = [(X+h)*p[d] + ((n-h)*p[d-1] if d else 0) for d in range(5)]
        P.append(p)
    dp = {0: [1, 0, 0, 0, 0]}
    for i in range(r):
        nxt = {}
        for mask, p in dp.items():
            for l, j in enumerate(J):
                if mask >> l & 1:
                    continue
                sign = (-1)**((mask >> (l+1)).bit_count())
                dst = nxt.setdefault(mask | (1 << l), [0]*5)
                q = P[i+j]
                for d in range(5):
                    dst[d] += sign*sum(p[e]*q[d-e] for e in range(d+1))
        dp = nxt
    v = dp[(1 << r)-1][4]
    out = []
    for _ in range(S+1):
        c = (v + X//2) % X - X//2
        out.append(c)
        v = (v-c)//X
    assert v == 0
    return out

cases = set()
for r in range(1, 9):
    for offset in range(3):
        cases.add(tuple(range(offset, offset+r)))
    if r >= 3:
        for parts in [(1, 2, 3), (1, 3, 5), (2, 4, 7)]:
            p = (0,)*(r-3) + parts
            cases.add(tuple(i+u for i, u in enumerate(p)))
    if r >= 4:
        p = (1,)*(r-3) + (2, 3, 4)
        cases.add(tuple(i+u for i, u in enumerate(p)))

counts = Counter()
first = {}
byrank = Counter()
pos = zeros = neg = 0
for J in sorted(cases, key=lambda j: (len(j), j)):
    C, result = quartic(J)
    actual = from_81(J)
    assert actual == result + [0]*(len(actual)-len(result)), J
    byrank[len(J)] += 1
    pos += sum(c > 0 for c in actual)
    zeros += actual.count(0)
    neg += sum(c < 0 for c in actual)
    for H, c in C.items():
        counts[len(H), (c > 0)-(c < 0)] += 1
        if c < 0 and len(H) not in first:
            first[len(H)] = (J, H, c, [(i,a) for i,a in enumerate(actual) if a])
    if J in ((1,2,3), (1,3,5), (0,2,4,6)):
        print("example", J, "nonzero (x-degree, coefficient):",
              [(i,a) for i,a in enumerate(actual) if a], flush=True)
    if any(c < 0 for c in actual):
        S = comb(len(J), 2)+sum(J)
        print("WITNESS I,J,(x,a,b),coefficient:", tuple(range(len(J))), J,
              [(i,S-i-4,4,c) for i,c in enumerate(actual) if c < 0], flush=True)
        break

print("verified lists by rank:", sorted(byrank.items()))
print("actual coefficient counts (+,0,-):", pos, zeros, neg)
print("group counts by s in order (+,0,-):",
      [(s, tuple(counts[s,sg] for sg in (1,0,-1))) for s in range(5)])
print("first negative group per size, with recombined exact polynomial:", first)
```
