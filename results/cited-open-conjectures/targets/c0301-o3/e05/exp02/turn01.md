```python
from collections import Counter
from math import isqrt

# Bits 0..4: bottom even row; 5..9: middle odd row; 10..14: top even row.
L = 5
weight = [2*j for j in range(1, 6)] + [2*j-1 for j in range(1, 6)] + [2*j for j in range(1, 6)]
pred = [0]*15
for j in range(L):
    pred[5+j] = (1 << j) | ((1 << (j-1)) if j else 0)
    pred[10+j] = (1 << (5+j)) | ((1 << (6+j)) if j+1 < L else 0)

def is_filter(s):
    return all(not (s & p) or (s >> v) & 1 for v, p in enumerate(pred))

states = [s for s in range(1 << 15) if is_filter(s)]
idx = {s:i for i,s in enumerate(states)}
cost = [sum(weight[v] for v,p in enumerate(pred) if (s >> v) & 1 and not (s & p))
        for s in states]
edges = [[(i,idx[s | (1 << v)]) for i,s in enumerate(states)
          if not (s >> v) & 1 and (s | (1 << v)) in idx] for v in range(15)]
print("filters, covers, layer-cost histogram:", len(states), sum(map(len, edges)),
      sorted(Counter(cost).items()), flush=True)

den = [1]
for w in weight:
    den = [a-b for a,b in zip(den+[0]*w, [0]*w+den)]

# A frequency array equals a descending sequence of t filters:
# take the superlevel sets of the maximum path sums ending at each vertex.
# A vertex contributes its weight on precisely the layers on which it is minimal.
T = 48
Dmax = 10*T+11
bits = ((T+2)**15).bit_length()
mask = (1 << (bits*(Dmax+1))) - 1
digit = (1 << bits) - 1

def coeff(p, d):
    return (p >> (bits*d)) & digit

def run(a):
    mid = 1 << 5
    p = []
    for s,c in zip(states,cost):
        if a and not (s & mid):
            p.append(0)
        else:
            c -= int(bool(a and (s & mid) and not (s & pred[5])))
            p.append(1 << (bits*c))
    result = {}
    for t in range(1,T+1):
        if t >= 32:
            d = 10*t+11
            raw = sum(v for s,v in zip(states,p) if not a or not (s & mid))
            val = sum(h*coeff(raw,d-r) for r,h in enumerate(den) if h)
            pts = [(i,j) for i in range(-isqrt(16),5) for j in range(-4,5)
                   if (t+2)*(i*i+j*j)-(2*a+1)*i == d]
            jac = sum(1 if (i+j)%2 == 0 else -1 for i,j in pts)
            result[t] = val
            if t in (32,40,48) or val != t+1+jac:
                print("t, profile, D, raw[D], V5[D], J[D], lattice points, discrepancy:",
                      t,(a,t-2*a,a),d,coeff(raw,d),val,jac,pts,val-(t+1)-jac,flush=True)
        if t != T:
            for pairs in edges:
                for lo,hi in pairs:
                    p[lo] += p[hi]
            p = [(v << (bits*c)) & mask for v,c in zip(p,cost)]
    return result

A,B = run(0),run(1)
print("A:",list(A.values()))
print("B:",list(B.values()))
print("paired differences:",dict(Counter(B[t]-A[t] for t in A)))
```
