```python
from collections import Counter

M = 256  # quotient odd residue 2*j+1 has index j modulo 256
FULL = (1 << M) - 1
HALF = (1 << 128) - 1
W = tuple(i for i in range(32) if i % 3 != 0)

def rot(x, s):
    s %= M
    return ((x << s) & FULL) | (x >> (M - s))

def fiber(j, shift, deleted):
    return sum(1 << (j + 8*((i + shift) % 32)) for i in W if i != deleted)

rows = {(j, u, t): fiber(j, u, t)
        for j in range(8) for u in range(32) for t in (-1,) + W}
inv3 = pow(3, -1, M)
lift_hist = Counter()
cap_hist = Counter()
both_survive = 0
peak = best = None

for h in range(8):
    for t in W:
        for b in range(32):
            # Adding a to every fiber shift translates J by 8*a.
            J = sum(rows[j, b*j % 32, -1 if j == h else t] for j in range(8))
            assert J.bit_count() == 161
            JJ = J | (J << M)
            steps = tuple(k for k in range(1, 128)
                          if not (J & (JJ >> k) & (JJ >> (2*k))))
            assert J & (JJ >> 128) & (JJ >> 256)
            s = len(steps)
            # Every unsigned quotient step has two unsigned lifts. Neither
            # 128 nor 256 is active in the lifted periodic index mask.
            lift_hist[2*s] += 32
            if peak is None or 2*s > peak[0]:
                peak = (2*s, h, t, b, steps)

            # Independent, quotient-only obstruction using actual mixed cubes.
            # For each odd r with r,3r selected, (r,r,r) forbids 2r.
            pre = sum(1 << j for j in range(M) if (J >> ((3*j+1) % M)) & 1)
            for a in range(32):
                bad = J & rot(pre, (inv3-1)*8*a)
                f = ((bad | (bad >> 128)) & HALF).bit_count()
                # For E={k:2k selected}, e=|E|, v=# even k in E:
                # v >= e-(128-f), and |E intersect double^{-1}(E)|
                # >= e+2v-256. Every index in this intersection must be
                # active, by the cube (2k,2k,2j+1). There are 2*s such steps.
                cap = (512 + 2*s - 2*f) // 3
                cap_hist[cap] += 1
                both_survive += (2*s >= 45 and cap >= 160)
                if best is None or cap > best[0]:
                    best = (cap, h, t, a, b, s, f)

assert sum(lift_hist.values()) == sum(cap_hist.values()) == 172032
# Cross-check the capacity witness directly in residue coordinates.
cap, h, t, a, b, s, f = best
O = {2*j+1 + 16*((i+a+b*j) % 32)
     for j in range(8) for i in W if j == h or i != t}
assert len(O) == 161
assert f == len({2*r % 512 for r in O if 3*r % 512 in O})
L = {(r-1)//2 + d for r in O for d in (0, 256)}
assert 2*s == sum(not any((j+k) % 512 in L and (j+2*k) % 512 in L for j in L)
                  for k in range(1, 257))

print("Lifted unsigned active steps: parameter counts", sorted(lift_hist.items()))
print("Peak (lifted count,h,t,b,quotient steps), a=0:", peak)
print("Pass 45-step filter:", sum(n for k,n in lift_hist.items() if k >= 45))
print("Quotient even-capacity upper bound: parameter counts", sorted(cap_hist.items()))
print("Best upper bound (cap,h,t,a,b,quotient unsigned count,forbidden doubles):", best)
print("Pass both necessary tests:", both_survive)
```
