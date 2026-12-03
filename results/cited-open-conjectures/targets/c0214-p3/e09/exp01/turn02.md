```python
from fractions import Fraction
from math import comb, factorial

cuts = (4, 8, 16, 24)
N = 48
D = 48 + 47 + 46 - min(cuts)
fac = [factorial(i) for i in range(D+1)]
weight = [tuple((-1)**k * fac[k] * fac[d-1-k] for k in range(d))
          for d in range(D+1)]

def slope_formula(s, A, B, C):
    # Expansion of the conditioned path determinant along its first column.
    return (2 + Fraction((A-C-4)*(C+1), comb(A+C, C))
              + Fraction((A-B-2)*(C-s+1)*(A-2), comb(A+B, B))) / (A*(A-1)*(A-2))

layers = [[] for _ in range(D+1)]
for s in cuts:
    for A in range(s, N+1):
        for B in range(A):
            for C in range(max(B, 1)):
                layers[A+B+C-s].append((s, A, B, C))

# Evaluate d!*Omega(t)/t in a radix large enough to recover every signed
# monomial coefficient. Each extension contributes a product with absolute
# coefficient sum <= (k+1)!*(d-k)! <= d!, and there are at most 3^d extensions.
nb = ((2*3**D*fac[D]).bit_length()+7)//8
h = 8*nb
bias_digit = (1 << (h-1))-1
bias = 0
assert 3**D < 1 << 256

prev = {state: (1, 0, 0) for state in layers[0]}
zero = (0, 0, 0)
basis = [1]
best = {}
by_cut = {s: [0, 0, 0, 0] for s in cuts}  # shapes, positive, zero, negative coefficients
bad = None
for d in range(1, D+1):
    if d > 1:
        # basis[k] = product(R+j, j=-k,...,d-1-k)/R, R=2^h.
        basis = [(v << h)+(d-1-k)*v for k,v in enumerate(basis)] + [
                 (basis[-1] << h)-(d-1)*basis[-1]]
    bias = (bias << h) + bias_digit
    curr = {}
    for state in layers[d]:
        s,A,B,C = state
        x = prev.get((s,A-1,B,C), zero)
        y = prev.get((s,A,B-1,C), zero)
        z = prev.get((s,A,B,C-1), zero)
        p = (x[0]+((x[1]+x[2]) << 256), y[0]+y[1]+(y[2] << 256), sum(z))
        curr[state] = p
        if A < 12 or C < s+2:
            continue
        packed = sum(p)
        raw = packed.to_bytes(32*((packed.bit_length()+255)//256), "little")
        ak = [int.from_bytes(raw[i:i+32], "little") for i in range(0,len(raw),32)]
        linear = sum(a*v for a,v in zip(ak, weight[d]))
        slope = Fraction(linear, fac[d])
        assert slope == slope_formula(*state), (state, slope, slope_formula(*state))
        w = C+2-s
        best[w] = min(best.get(w, (slope,state)), (slope,state))

        val = sum(a*v for a,v in zip(ak,basis))
        raw = (val+bias).to_bytes(nb*d, "little")
        assert int.from_bytes(raw[:nb], "little")-bias_digit == linear
        counts = by_cut[s]
        counts[0] += 1
        counts[1] += d
        for j,hi in enumerate(raw[nb-1::nb], 1):
            if hi < 128:
                coef = int.from_bytes(raw[(j-1)*nb:j*nb], "little")-bias_digit
                counts[1] -= 1
                counts[2+(coef < 0)] += 1
                if coef < 0 and bad is None:
                    bad = (state, j, Fraction(coef, fac[d]), ak)
    prev = curr

print("s: (shapes, positive, zero, negative nonconstant coefficients)", by_cut)
print("totals", tuple(map(sum, zip(*by_cut.values()))))
print("first negative:", bad)
for w, (v, state) in sorted(best.items()):
    s = max(cut for cut in cuts if cut+w <= N)
    assert state == (s,48,47,w+s-2)
print("all width minima match the closed formula; all slopes match it at their own parameters")
print("width steps that increase:", [w for w in sorted(best) if w-1 in best and best[w][0]>best[w-1][0]])
lo = min(best, key=lambda w: best[w][0])
hi = max(best, key=lambda w: best[w][0])
print("min/max widths", lo, hi, "relative spread", format(float((best[hi][0]-best[lo][0])/best[lo][0]), ".6g"))
```
