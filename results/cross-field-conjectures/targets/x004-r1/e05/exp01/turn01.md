```python
from collections import Counter
from random import Random

m = 12
identity = tuple(range(m))
rng = Random(315)

def swap(r, k):
    return r[:k] + (r[k+1], r[k]) + r[k+2:]

def rr(p, q):
    """Bit mask of agent 1's bundle, with item x in bit x."""
    used = first = i = j = 0
    for _ in range(m // 2):
        while used & (1 << p[i]):
            i += 1
        bit = 1 << p[i]
        first |= bit
        used |= bit
        while used & (1 << q[j]):
            j += 1
        used |= 1 << q[j]
    return first

def diff(x, y):
    return tuple(((x >> i) & 1) - ((y >> i) & 1) for i in identity)

def dot(u, v):
    return sum(a*b for a, b in zip(u, v))

def separator(u, v):
    """Integer w with w.u > 0 > w.v for nonzero, non-positively-proportional u,v."""
    a, b, d = dot(u, u), dot(v, v), dot(u, v)
    if a*b == d*d:
        assert d < 0
        w = u
    else:
        w = tuple((b+d)*x - (a+d)*y for x, y in zip(u, v))
    w = tuple(x - min(w) for x in w)
    assert dot(w, u) > 0 > dot(w, v)
    return w

reports = [tuple(rng.sample(identity, m)) for _ in range(256)]
P = [identity] + [swap(identity, k) for k in range(m-1)]
changed_sides = Counter()
per_report = Counter()
parallelograms = 0
survivors = []
example = None
for t, q in enumerate(reports):
    Q = [q] + [swap(q, k) for k in range(m-1)]
    X = [[rr(p, s) for s in Q] for p in P]
    count = 0
    for k in range(1, m):
        for l in range(1, m):
            a, b, c, d = X[0][0], X[k][0], X[k][l], X[0][l]  # 00,10,11,01
            changes = (a != b) + (b != c) + (c != d) + (d != a)
            changed_sides[changes] += 1
            if changes < 4:
                continue
            # The OR and AND encode the itemwise sum of two indicators exactly.
            if (a | c, a & c) == (b | d, b & d):
                parallelograms += 1
                continue
            w1 = separator(diff(b, a), diff(c, d))
            w2 = separator(diff(b, c), diff(a, d))  # agent 2 receives complements
            gains = (dot(w1, diff(b, a)), dot(w2, diff(b, c)),
                     dot(w1, diff(d, c)), dot(w2, diff(d, a)))
            assert min(gains) > 0
            survivors.append((t, k, l))
            count += 1
            if example is None:
                example = dict(report_index=t, q=q, cuts_one_based=(k,l),
                               masks_00_10_11_01=(a,b,c,d),
                               unrestricted_values=(w1,w2), strict_gains=gains)
    per_report[count] += 1

assert sum(changed_sides.values()) == 256*11**2
assert changed_sides[4] == parallelograms + len(survivors)
print("distinct sampled reports:", len(set(reports)))
print("squares by number of allocation-changing sides:", sorted(changed_sides.items()))
print("four changed sides but equal diagonal indicator sums:", parallelograms)
print("unrestricted strict-gain squares:", len(survivors))
print("histogram (survivors per report, number of reports):", sorted(per_report.items()))
print("first unrestricted witness (not a truthful-prefix certificate):", example)
```
