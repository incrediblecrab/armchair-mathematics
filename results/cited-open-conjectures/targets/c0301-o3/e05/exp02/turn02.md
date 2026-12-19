```python
from math import prod
from collections import Counter

w = list(range(2, 11, 2)) + list(range(1, 10, 2)) + list(range(2, 11, 2))
pred = [0]*15
for j in range(5):
    pred[5+j] = (1 << j) | ((1 << (j-1)) if j else 0)
    pred[10+j] = (1 << (5+j)) | ((1 << (6+j)) if j < 4 else 0)
S = [s for s in range(1 << 15)
     if all(not (s & p) or s & (1 << v) for v,p in enumerate(pred))]
idx = {s:i for i,s in enumerate(S)}
cost = [sum(w[v] for v,p in enumerate(pred) if s & (1 << v) and not (s & p))
        for s in S]
edges = [[(i,idx[s | (1 << v)]) for i,s in enumerate(S)
          if not s & (1 << v) and (s | (1 << v)) in idx] for v in range(15)]

# Each strict filter chain contributes a product of geometric series in
# z*q^s (z counts layers). r[s] bounds the pole order at z=q^(-s).
r = {}
height = []
for i,s in enumerate(S):
    h = 1 + max((height[j] for j,u in enumerate(S[:i])
                 if u & s == u and cost[j] == cost[i]), default=0)
    height.append(h)
    r[cost[i]] = max(r.get(cost[i],0), h)
lo = [s for s in sorted(r) if s < 10 for _ in range(r[s])]
hi = [s for s in sorted(r) if s >= 10 for _ in range(r[s])]
T = len(lo) + len(hi)
print("pole-order bounds:", sorted(r.items()), flush=True)
print("low order, high order, total:",len(lo),len(hi),T,flush=True)

# Exact Kronecker substitution. Every coefficient after at most len(hi)
# shift differences is bounded in absolute value by the displayed bound:
# <= (T+1)^15 arrays, multiplier l1 norm 2^15, <= 81 lattice monomials.
bound = (2**15 * (T+1)**15 + 81) << len(hi)
bits = bound.bit_length() + 1
print("digit width:",bits,flush=True)
lattice = [(i,i*i+j*j,1 if (i+j)%2==0 else -1)
           for i in range(-3,4) for j in range(-3,4) if i*i+j*j < 10]
mid = 1 << 5

def test(a):
    p = [(1 << (bits*(c-int(bool(a and s & mid and not s & pred[5])))))
         if not a or s & mid else 0 for s,c in zip(S,cost)]
    seq = []
    for t in range(1,T+1):
        v = sum(x for x,s in zip(p,S) if not a or not s & mid)
        for k in w:
            v -= v << (bits*k)
        low_jac = sum(sgn * (1 << (bits*((t+2)*c-(2*a+1)*i)))
                      for i,c,sgn in lattice)
        seq.append(v-low_jac)
        if t < T:
            for pairs in edges:
                for l,h in pairs:
                    p[l] += p[h]
            p = [x << (bits*c) for x,c in zip(p,cost)]
    # E sends t to t+1. Kill all slopes >=10 in the difference V5-low_jac.
    # The result satisfies the monic low-order recurrence for all t>=1.
    for s in hi:
        seq = [y-(x << (bits*s)) for x,y in zip(seq,seq[1:])]
    assert len(seq) == len(lo)
    print("endpoint, low-recurrence initial values certified zero:",
          a, sum(x == 0 for x in seq), "of", len(seq), flush=True)
    if any(seq):
        x = next(x for x in seq if x)
        print("first nonzero initial value: t, least q-degree, sign of evaluation:",
              next(t for t,x in enumerate(seq,1) if x),
              ((abs(x) & -abs(x)).bit_length()-1)//bits, (x>0)-(x<0), flush=True)

test(0)
test(1)
print("degree bound in t for the isolated slope-10 contribution:",r[10]-1)
```
