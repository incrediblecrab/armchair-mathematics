```python
from collections import Counter
from functools import cache
from math import comb

def edge_band(m, tail):
    lam = (4*m, 2*m)
    mu = (3*m, 3*m-2) + tail
    nmu = sum(i*r for i, r in enumerate(mu))
    U = m*sum(comb(r, 2) for r in lam) + nmu
    gap = nmu - lam[1]
    L = 3*m - 1
    zero = (0,)*(L+1)
    one = (1,) + zero[1:]

    # All series are over Z[x]/(x^(L+1)), x=1/t.
    def mul(p, q):
        if p == one or q == zero:
            return q
        if q == one or p == zero:
            return p
        r = [0]*(L+1)
        for i, c in enumerate(p):
            if c:
                for j in range(L+1-i):
                    r[i+j] += c*q[j]
        return tuple(r)

    @cache
    def psi(parent, child):
        # Horizontal branching: product of b_child(s)/b_parent(s)
        # in changed rows and unchanged columns. This ratio is invariant
        # under simultaneous inversion of the two Macdonald parameters.
        exps = Counter()
        for i in range(2):
            if parent[i] == child[i]:
                continue
            for col in range(1, child[i]+1):
                if any(child[j] < col <= parent[j] for j in range(2)):
                    continue
                for shape, sign in ((child, 1), (parent, -1)):
                    arm = shape[i] - col
                    leg = int(i == 0 and col <= shape[1])
                    exps[m*arm + leg + 1] += sign
                    exps[m*(arm+1) + leg] -= sign
        p = list(one)
        for e, v in exps.items():
            if e > L:
                continue
            for _ in range(max(v, 0)):
                for j in range(L, e-1, -1):
                    p[j] -= p[j-e]
            for _ in range(max(-v, 0)):
                for j in range(e, L+1):
                    p[j] += p[j-e]
        return tuple(p)

    @cache
    def monomial(shape, weight):
        a, b = shape
        if max(weight) > a:
            return zero
        if len(weight) == 1:
            return one if shape == (weight[0], 0) else zero
        w = weight[-1]
        size = a+b-w
        out = [0]*(L+1)
        lo, hi = max(0, size-a), min(b, size-b)
        if len(weight) == 2:
            hi = min(hi, 0)
        for v in range(lo, hi+1):
            child = (size-v, v)
            p = monomial(child, weight[:-1])
            if p != zero:
                for j, c in enumerate(mul(psi(shape, child), p)):
                    out[j] += c
        return tuple(out)

    # Undo the kernel transfers in decreasing destination order.
    # A positive transfer r has reversed weight x^(-r)*(1-x).
    edges = [(i, j) for j in range(len(mu)-1, 0, -1) for i in range(j)]
    flows = Counter()
    def visit(pos, weight, total, used):
        if weight[0] > lam[0]:
            return
        if pos == len(edges):
            flows[weight, gap-total, used] += 1
            return
        i, j = edges[pos]
        v = list(weight)
        for r in range(weight[j]+1):
            visit(pos+1, tuple(v), total+r, used+int(r != 0))
            v[i] += 1
            v[j] -= 1
    visit(0, mu, 0, 0)

    out = [0]*(L+1)
    for (weight, shift, used), count in flows.items():
        p = monomial(lam, weight)
        if p == zero:
            continue
        # n(mu)-n(weight)=sum((j-i)*r_ij), and every supported
        # weight has n(weight)>=n(lambda), so no truncation loss.
        assert shift >= 0
        for j in range(used+1):
            start = shift+j
            c = count*(-1)**j*comb(used, j)
            for i in range(L+1-start):
                out[start+i] += c*p[i]

    # Reversed normalized integral hooks: multiply by [e]_x per cell.
    for i, row in enumerate(lam):
        for col in range(1, row+1):
            e = m*(row-col) + int(i == 0 and col <= lam[1]) + 1
            s = 0
            new = []
            for j in range(L+1):
                s += out[j]
                if j >= e:
                    s -= out[j-e]
                new.append(s)
            out = new
    assert out[0] == 1
    monomial.cache_clear()
    psi.cache_clear()
    return U, tuple(out[2*m:])

bands = {}
neg = []
for tail, lo, hi in [((2,), 4, 12), ((1,1), 3, 16)]:
    for m in range(lo, hi+1):
        U, band = edge_band(m, tail)
        bands[tail, m] = band
        for h, c in enumerate(band, 2*m):
            if c < 0:
                neg.append((m, tail, U-h, c))
        print("tail", tail, "m", m, "degrees", (U-3*m+1, U-2*m),
              "min/max", (min(band), max(band)),
              "increasing with h", all(a < b for a,b in zip(band, band[1:])))
        if m == lo:
            print("  first band in increasing degree:", band[::-1])

for m in range(4, 13):
    diffs = [b-a for a,b in zip(bands[(2,), m], bands[(1,1), m])]
    print("m", m, "singleton-pair minus two-box at equal offset, min/max:",
          min(diffs), max(diffs))
all_values = [v for band in bands.values() for v in band]
print("total / positive / zero / negative:", len(all_values),
      sum(v > 0 for v in all_values), all_values.count(0), len(neg))
print("negative coordinates (m,tail,d,A):", neg)
```
