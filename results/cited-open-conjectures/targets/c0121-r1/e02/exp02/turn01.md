```python
from collections import Counter, defaultdict
from fractions import Fraction

def fan(i, j):
    terms = []
    for t in range(i, j):
        e = [0] * 7
        for r, delta in ((i-1, 1), (j-1, 1), (t-1, -1), (t, -1)):
            if 1 <= r <= 7:
                e[r-1] += delta
        terms.append(tuple(e))
    return terms

def multiply(P, terms):
    Q = defaultdict(int)
    for e, value in P.items():
        for f in terms:
            Q[tuple(x+y for x, y in zip(e, f))] += value
    return dict(Q)

# Within a layer the exponent order is (x1,x2,x4,x6,x7).
# On a line of fixed s=exp(x_i)+exp(x4), write x_i^t*x4^(s-t)
# as x4^s*z^t. Removing min(t) clears the Laurent shift in z.
def divide_binomial(F, i):
    lines = defaultdict(dict)
    for e, value in F.items():
        key = list(e)
        key[2] += key[i]
        key[i] = 0
        lines[tuple(key)][e[i]] = value
    Q = {}
    for key, row in lines.items():
        previous = 0
        lo, hi = min(row), max(row)
        for t in range(lo, hi):
            current = row.get(t, 0) - previous
            if current:
                e = list(key)
                e[i], e[2] = t, key[2]-1-t
                Q[tuple(e)] = current
            previous = current
        assert row[hi] == previous, ("nonzero remainder", i, key, row)
    return Q

def binomial_terms(i):
    return [tuple(int(r == j) for r in range(5)) for j in (i, 2)]

D19, D14, D46, D69 = [fan(*ij) for ij in ((1,9), (1,4), (4,6), (6,9))]
stats = defaultdict(Counter)
widths = Counter()
best = {}
failures = []

def scan(powers, P):
    a,b,c,d = powers
    S = stats[a]
    S["products"] += 1
    layers = defaultdict(dict)
    for (x1,x2,x3,q,x5,x6,x7), value in P.items():
        if x3 < 0 and x5 < 0:
            layers[-x3,-x5][x1,x2,q,x6,x7] = value
    assert set(layers) == {(h,k) for h in range(1,a-c)
                          for k in range(1,a-c-h+1)}
    for (h,k), F in layers.items():
        S["layers"] += 1
        Q = F
        for i, power in ((1,h), (3,k)):
            for _ in range(power):
                Q = divide_binomial(Q, i)
        assert all(v > 0 for v in Q.values())
        back = Q
        for i, power in ((3,k), (1,h)):
            for _ in range(power):
                back = multiply(back, binomial_terms(i))
        assert back == F, ("multiply-back mismatch", powers, h, k)

        rows = defaultdict(dict)
        for (x1,x2,q,x6,x7), value in Q.items():
            rows[x1,x2,x6,x7][q] = value
        for fixed, row in rows.items():
            lo, hi = min(row), max(row)
            seq = tuple(row.get(q,0) for q in range(lo,hi+1))
            widths[len(seq)] += 1
            S["slices"] += 1
            gap = 0 in seq
            mode = seq.index(max(seq))
            nonuni = (any(seq[j] > seq[j+1] for j in range(mode)) or
                      any(seq[j] < seq[j+1] for j in range(mode,len(seq)-1)))
            S["gapped"] += gap
            S["nonunimodal"] += nonuni
            if (gap or nonuni) and len(failures) < 4:
                failures.append(("shape", powers, (h,k), fixed, lo, seq))
            for j in range(1,len(seq)-1):
                L,C,R = seq[j-1:j+2]
                if not L*R:
                    continue
                S["positive_neighbor_centers"] += 1
                S["negative_minors"] += C*C < L*R
                S["equal_minors"] += C*C == L*R
                ratio = Fraction(C*C, L*R)
                witness = (powers, (h,k), fixed, lo+j, (L,C,R), lo, seq)
                if a not in best or ratio < best[a][0]:
                    best[a] = (ratio, witness)
                if ratio < 1 and len(failures) < 4:
                    failures.append(("minor", witness))

P = {(0,)*7: 1}
for a in range(1,8):
    P = multiply(P, D19)
    if a < 3:
        continue
    B = P
    for b in (1,2):
        B = multiply(B, D14)
        C = B
        for c in (1,2):
            C = multiply(C, D46)
            D = C
            for d in (1,2):
                if a+b+c+d > 11:
                    break
                D = multiply(D, D69)
                scan((a,b,c,d), D)

total = Counter()
for a in sorted(stats):
    total.update(stats[a])
    print("a =", a, dict(stats[a]), "min ratio =", str(best[a][0]) if a in best else None)
print("TOTAL", dict(total), "slice width histogram", sorted(widths.items()))
print("Witness format: (powers, (h,k), exps(x1,x2,x6,x7), center q, triple, first q, full slice)")
if best:
    print("Global minimum and witness:", min(best.values()))
print("Failures:", failures)
```
