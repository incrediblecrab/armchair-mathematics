```python
from fractions import Fraction as Q
from functools import cache
from math import comb

def tree(m, kind):
    c = 2*m + 1
    arms = {"T": ((m, m), (c-1, c+1)),
            "W": ((m, m), (c, c)),
            "T'": ((m, c), (m, c))}[kind]
    children = [[]]

    def extend(v, length):
        for _ in range(length):
            u = len(children)
            children.append([])
            children[v].append(u)
            v = u
        return v

    other = extend(0, c)
    for hub, pair in zip((0, other), arms):
        for length in pair:
            extend(hub, length)
    assert len(children) == 8*m + 4
    return children

def expansions(children, D, need_G):
    one = [1] + [0]*D

    def add(a, b):
        return [x+y for x, y in zip(a, b)]

    def mul(a, b):
        out = [0]*(D+1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b[:D+1-i]):
                    if y:
                        out[i+j] += x*y
        return out

    # Integer transfer for 2^(n-1) R: each equal-color edge has
    # multiplicity 2, each unequal-color edge has multiplicity 1.
    rows, totals = {}, {}
    for v in reversed(range(len(children))):
        rows[v] = []
        for color in range(D+1):
            p = one
            for w in children[v]:
                p = mul(p, add(totals[w], rows[w][color]))
            rows[v].append([0]*color + p[:D+1-color])
        totals[v] = list(map(sum, zip(*rows[v])))
        for w in children[v]:
            del rows[w], totals[w]
    R = [Q(x, 2**(len(children)-1)) for x in totals[0]]
    if not need_G:
        return R, None

    # Direct normalized edge inclusion-exclusion for G, without log weights
    # or shape counts. A selected edge gives -u; a closed k-vertex
    # component gives h_k = u/(1-(1-u)^k).
    @cache
    def h(k):
        den = [(-1)**j * comb(k, j+1) for j in range(min(k, D+1))]
        out = [Q(1, k)]
        for t in range(1, D+1):
            out.append(-sum((den[j]*out[t-j]
                             for j in range(1, min(t+1, len(den)))), Q(0))/k)
        return out

    def close(states):
        p = [0]*(D+1)
        for k, a in states.items():
            p = add(p, mul(a, h(k)))
        return p

    states = {}
    for v in reversed(range(len(children))):
        A = {1: one}
        for w in children[v]:
            B = states.pop(w)
            closed = close(B)
            C = {k: mul(a, closed) for k, a in A.items()}
            for k, a in A.items():
                for j, b in B.items():
                    if k+j <= D+1:
                        p = C.setdefault(k+j, [0]*(D+1))
                        for t, x in enumerate(mul(a, b)[:-1], 1):
                            p[t] -= x
            A = C
        states[v] = A
    return R, close(states[0])

for m in range(3, 9):
    s = 2*m+3
    rt, gt = expansions(tree(m, "T"), s, True)
    rw, _ = expansions(tree(m, "W"), s, False)
    rp, gp = expansions(tree(m, "T'"), s, True)
    k = 2*m+1
    separate = Q(3, 4)**(2*m)/8
    assert rt[:k] == rw[:k] == rp[:k]
    assert rt[k]-rw[k] == -separate and rw[k]-rp[k] == separate
    assert gt[:s] == gp[:s]
    g = [Q(0)]
    for j in range(1, s+1):
        g.append(Q(1, j+1) - sum(g[i]/(j-i+1) for i in range(1, j)))
    assert gt[s]-gp[s] == -2*g[s] < 0
    first_R = next(((j, rt[j]-rp[j]) for j in range(k+1, s+1)
                    if rt[j] != rp[j]), None)
    print("m =", m, "| opposing R gaps at", k, "= -/+", str(separate),
          "| next R difference:", str(first_R),
          "| first G difference:", s, str(gt[s]-gp[s]), flush=True)
```
