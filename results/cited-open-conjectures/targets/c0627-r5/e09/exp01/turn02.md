```python
from collections import Counter
from math import comb

# Count labelled capacity vectors, keeping the zero capacity separate.
# Each type has capacity 27*p + residual; there are 11 packet locations.
site = Counter((min(a, b)//3, a+b) for a in range(27) for b in range(27))
dp = {(0, 0): 1}
for _ in range(5):
    nxt = Counter()
    for (B, n), v in dp.items():
        for (u, t), w in site.items():
            nxt[B+u, n+t] += v*w
    dp = nxt

rows = []
for m in range(10):
    total = miss = 0
    for z in range(27):
        for B in range(41):
            n = dp.get((B, 265-27*m-z), 0) * comb(m+10, 10)
            total += n
            if n and not any(0 <= 135-27*j-6*u <= z
                             for j in range(min(m, 5)+1) for u in range(B+1)):
                miss += n
    rows.append((m, total, miss))
assert sum(t for _, t, _ in rows) == comb(275, 10)
assert [m for m, _, miss in rows if miss] == [4]
print("(packet count, labelled capacity vectors, packet/triple filter misses):", rows)
print("total labelled capacity vectors:", comb(275, 10))

# Universal infeasibility certificate for the remaining avoidance constraints.
# With four reserved packets, ANY nonempty residual zero sum of length
# divisible by 27 can be completed to 135. Lift each residual term g to
# (g,1) in C_27^6. In its F_3 group ring write each generator as 1+u_i.
# Check the truncation relation and the Hilbert function at degree 157.
assert [comb(27, j) % 3 for j in range(28)] == [1]+[0]*26+[1]
hilbert = [1]
for _ in range(6):
    h = [0]*(len(hilbert)+26)
    for j, v in enumerate(hilbert):
        for k in range(27):
            h[j+k] += v
    hilbert = h
reslen = 265-4*27
assert reslen == len(hilbert) == 157 and sum(hilbert) == 27**6
print("residual length, largest nonzero degree, top coefficient:",
      reslen, len(hilbert)-1, hilbert[-1])
print("(residual length selected, reserved packets needed):",
      [(j*27, 5-j) for j in range(1, reslen//27+1)])

# Independently instantiate the full forbidden-pair table for a deficit-9
# profile that misses the first filter. No restriction on packet use here.
a, b, z = (125,26,26,26,26), (2,2,2,2,26), 2
assert sum(a)+sum(b)+z == 265
local = [{(r,h): sorted({x+y for y in range(r, bi+1, 3)
                         for x in range((y-9*h) % 27, ai+1, 27) if x+y <= 135})
          for r in range(3) for h in range(3)} for ai,bi in zip(a,b)]
forbidden = [0]*243
mask = (1 << 136)-1
def walk(i, rho, out, lengths):
    if i == 5:
        if lengths >> 135:
            forbidden[rho] |= 1 << out
        return
    for (r,h), steps in local[i].items():
        new = 0
        for s in steps:
            new |= lengths << s
        walk(i+1, rho+r*3**i, out+h*3**i, new & mask)
walk(0, 0, 0, (1 << (z+1))-1)
full = [i for i,f in enumerate(forbidden) if f.bit_count() == 243]
print("example capacities:", a, b, z)
print("forbidden pairs out of 59049:", sum(f.bit_count() for f in forbidden))
print("inputs forbidding every output:", len(full),
      "first such input:", tuple(full[0]//3**i % 3 for i in range(5)) if full else None)
```
