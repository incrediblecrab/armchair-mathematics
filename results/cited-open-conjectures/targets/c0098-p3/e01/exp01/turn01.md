```python
from collections import Counter
from itertools import combinations, product
from math import comb

def experiment(p):
    V = list(product(range(p), repeat=3))
    zero = (0, 0, 0)
    # Every nonplanar set contains an affine frame, which an invertible
    # affine map sends to these four points without changing its count.
    frame = (zero, (1, 0, 0), (0, 1, 0), (0, 0, 1))
    extra = [a for a in V if a not in frame]
    norm = {}
    for v in V[1:]:
        inv = pow(next(x for x in v if x), -1, p)
        norm[v] = tuple(x * inv % p for x in v)
    bits = {v: 1 << i for i, v in enumerate(sorted(set(norm.values())))}

    def direction(a, b):
        return norm[tuple((x-y) % p for x, y in zip(a, b))]

    def edge(a, b):
        return bits[direction(a, b)]

    base = 0
    for a, b in combinations(frame, 2):
        base |= edge(a, b)
    fixed = []
    for a in extra:
        m = base
        for b in frame:
            m |= edge(a, b)
        fixed.append(m)
    edges = [[0 if a == b else edge(a, b) for b in extra] for a in extra]

    hist = Counter()
    best = p*p+p+2
    witness = None
    def visit(prefix, start, mask, left):
        nonlocal best, witness
        for i in range(start, len(extra)-left+1):
            m = mask | fixed[i]
            for j in prefix:
                m |= edges[j][i]
            if left > 1:
                visit(prefix+(i,), i+1, m, left-1)
            else:
                d = m.bit_count()
                hist[d] += 1
                if d < best:
                    best = d
                    witness = frame + tuple(extra[j] for j in prefix+(i,))
    visit((), 0, base, p-4)
    assert sum(hist.values()) == comb(p**3-4, p-4)
    secants = Counter(direction(a,b) for a,b in combinations(witness,2))
    assert len(secants) == best and sum(secants.values()) == comb(p,2)

    # Compute the first nonzero moment as a formal polynomial, not just
    # at selected projection vectors. Keys are exponent triples.
    for r in range(1, p-1):
        moment = {}
        for i in range(r+1):
            for j in range(r-i+1):
                k = r-i-j
                c = (comb(r,i)*comb(r-i,j) *
                     sum(x**i*y**j*z**k for x,y,z in witness)) % p
                if c:
                    moment[i,j,k] = c
        if moment:
            break
    assert moment
    print("p =", p, "normalized sets =", sum(hist.values()),
          "D histogram =", sorted(hist.items()))
    print("minimum =", best, "sets with D <= p+1 =",
          sum(n for d,n in hist.items() if d <= p+1))
    print("minimizer =", witness)
    print("normalized directions and pair multiplicities =", sorted(secants.items()))
    print("r =", r, "M_r =", moment, flush=True)

for p in (5, 7):
    experiment(p)
```
