```python
from collections import defaultdict
from fractions import Fraction
from itertools import product

# Pack (x0,x1,x2,y0,y1,y2) exponents into six base-32 digits.
# Each individual exponent lies in [-8,8], so adding term shifts cannot carry.
U = [32**i for i in range(6)]
offset = 12
origin = offset * sum(U)
paired, full = [], []
for i in range(3):
    j, k = (i+1) % 3, (i+2) % 3
    x, w, v, y, t = U[i], U[j], U[k], U[3+i], U[3+j]
    p = [-x] + [-w-y-t+h*x+g*w for h, g in product(range(2), repeat=2)]
    paired.append(p)  # first two Ptolemy summands, including 1/x_i
    full.append(p + [-x-w+v-y+h*x for h in range(2)])

def expand(powers, terms):
    f = {origin: 1}
    for i, power in enumerate(powers):
        for _ in range(power):
            g = defaultdict(int)
            for e, c in f.items():
                for shift in terms[i]:
                    g[e+shift] += c
            f = g
    return f

# Statistics: representatives, nonzero wing slices, internal zero entries,
# nonunimodal slices, positive-neighbor centers, equality, negative minor,
# centers with a parity hole in the paired-only subtotal.
stats = defaultdict(lambda: [0]*8)
best = {}
first_repair = {}
failures = []

for d in range(1, 9):
    for a in range(d+1):
        for b in range(d-a+1):
            powers = (a, b, d-a-b)
            if powers != min(powers, powers[1:]+powers[:1], powers[2:]+powers[:2]):
                continue
            group = "positive" if min(powers) else "boundary"
            S = stats[group, d]
            S[0] += 1
            F, P = expand(powers, full), expand(powers, paired)
            assert sum(F.values()) == 7**d and sum(P.values()) == 5**d
            assert all(c <= F.get(e, 0) for e, c in P.items())
            for j in range(3, 6):
                unit = U[j]
                clear = ~(31*unit)
                rows = {}
                for e, c in F.items():
                    key = e & clear
                    if key not in rows:
                        rows[key] = [0]*(d+1)
                    q = (e//unit) % 32 - offset
                    assert -d <= q <= 0
                    rows[key][q+d] = c
                S[1] += len(rows)
                for key, row in rows.items():
                    lo = next(i for i, c in enumerate(row) if c)
                    hi = next(i for i in range(d, -1, -1) if row[i])
                    S[2] += row[lo:hi+1].count(0)
                    peak = row.index(max(row))
                    nonuni = (any(row[i] > row[i+1] for i in range(lo, peak))
                              or any(row[i] < row[i+1] for i in range(peak, hi)))
                    S[3] += nonuni

                    def witness(i):
                        fixed = tuple(None if h == j else (key//U[h]) % 32 - offset
                                      for h in range(6))
                        sub = tuple(P.get(key+(offset+t-d)*unit, 0)
                                    for t in range(lo, hi+1))
                        allc = tuple(row[lo:hi+1])
                        return dict(powers=powers, fixed=fixed, q_start=lo-d,
                                    center=i-d, paired_only=sub,
                                    uses_single=tuple(v-w for v, w in zip(allc, sub)),
                                    full=allc)

                    if nonuni and len(failures) < 3:
                        failures.append(witness(peak))
                    for i in range(lo+1, hi):
                        L, C, R = row[i-1:i+2]
                        den, num = L*R, C*C
                        if not den:
                            continue
                        S[4] += 1
                        S[5] += num == den
                        S[6] += num < den
                        if num < den and len(failures) < 3:
                            failures.append(witness(i))
                        e = key + (offset+i-d)*unit
                        hole = e-unit in P and e+unit in P and e not in P
                        if hole:
                            S[7] += 1
                            if group not in first_repair:
                                first_repair[group] = witness(i)
                        for label in (("all", "paired-hole") if hole else ("all",)):
                            k = group, d, label
                            old = best.get(k)
                            if old is None or num*old[1] < old[0]*den:
                                best[k] = (num, den, witness(i))

print("Columns: degree, reps, slices, internal zeros, nonunimodal slices, "
      "positive-neighbor centers, equality, negative minors, paired holes, "
      "minimum full ratio, minimum full ratio at paired holes")
for group in ("positive", "boundary"):
    print(group)
    total = [0]*8
    for d in range(1, 9):
        S = stats.get((group, d))
        if not S:
            continue
        total = [v+w for v, w in zip(total, S)]
        mins = [best.get((group, d, h)) for h in ("all", "paired-hole")]
        print(d, *S, *(str(Fraction(*v[:2])) if v else "-" for v in mins))
    print("totals", *total)
    for label in ("all", "paired-hole"):
        vals = [v for (g, d, h), v in best.items() if g == group and h == label]
        if vals:
            v = min(vals, key=lambda v: Fraction(*v[:2]))
            print("minimum", label, Fraction(*v[:2]), v[2])
    print("first parity repair", first_repair.get(group))
print("failure witnesses", failures)
```
