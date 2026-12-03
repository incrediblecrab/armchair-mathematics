```python
from fractions import Fraction as F
from functools import cache
from math import comb, factorial, lcm

P = 9
shape = [tuple(x for x in range(P, 0, -1) if m & (1 << (x-1)))
         for m in range(1 << P)]
idx = {v: i for i, v in enumerate(shape)}

def inside(a, b):
    return len(a) <= len(b) and all(x <= y for x, y in zip(a, b))

# A strict chain adds nonempty layers. For a weak layer, removing its
# cells in reverse row-major order gives exactly one path per subideal.
edges = {}
for top, a in enumerate(shape):
    for i, v in enumerate(a):
        if i+1 < len(a) and v-1 == a[i+1]:
            continue
        b = a[:i] + ((v-1,) if v > 1 else ()) + a[i+1:]
        edges.setdefault((i+1, i+v), []).append((idx[b], top))
edge_order = [e for cell in sorted(edges, reverse=True) for e in edges[cell]]
D = lcm(*range(1, P*(P+1)//2+1))

@cache
def count(hi, lo):
    if not inside(lo, hi):
        return 0
    return sum(inside(lo, x) and inside(x, hi)
               for x in shape if not x or x[0] <= (hi[0] if hi else 0))

@cache
def W(p, j, y):
    return F((p-y-2*j)*factorial(p-j-1)*factorial(y+j-1), factorial(p+y))

def C(a, b):
    return tuple(count(a[j+1:], b[j-1:]) for j in range(1, len(a)))

all_nonempty = free_pairs = step_pairs = lower_than_both = 0
neg_actual = zeros_free = mismatch = 0
first_mismatch = first_negative = None
best = None
example = (7, 4, 3, 2, 1)
example_inner = (4,)
for top, a in enumerate(shape):
    if not a:
        continue
    r, p = len(a), a[0]
    v = [0]*len(shape)
    v[top] = 1
    lin = [0]*len(shape)
    chain_example = []
    for d in range(1, sum(a)+1):
        new = v.copy()
        for u, w in edge_order:
            new[u] += new[w]
        v = [x-y for x, y in zip(new, v)]
        mult = (D//d) * (1 if d%2 else -1)
        for u, n in enumerate(v):
            if n:
                lin[u] += mult*n
        if a == example:
            chain_example.append(v[idx[example_inner]])
    base = F(1, r*comb(p, r))
    weights = [W(p, j, a[j]) for j in range(1, r)]
    empty_C = C(a, ())
    S = [base+sum(x*y for x,y in zip(empty_C[k:], weights[k:])) for k in range(r-1)]
    for u,b in enumerate(shape):
        if b == a or not inside(b, a):
            continue
        all_nonempty += 1
        if lin[u] < 0:
            neg_actual += 1
            if first_negative is None:
                first_negative = (a,b,F(lin[u],D))
        if len(b) > r-2 or not inside(b, a[1:]):
            continue
        free_pairs += 1
        val = F(lin[u],D)
        zeros_free += val == 0
        c = C(a,b)
        ratios = [F(x,y) for x,y in zip(c,empty_C)]
        deltas = [v-u for u,v in zip([0]+ratios, ratios)]
        assert min(deltas) >= 0 and sum(deltas) == 1
        reconstructed = sum(x*y for x,y in zip(deltas, S))
        if reconstructed != val:
            mismatch += 1
            if first_mismatch is None:
                first_mismatch = (a,b,val,reconstructed)
    for k,s in enumerate(S):
        b = a[1:k+1]
        step_pairs += 1
        assert F(lin[idx[b]],D) == s, (a,b,k+1,s,F(lin[idx[b]],D))
        if s < min(S[0],base):
            lower_than_both += 1
            rec = (sum(a),a,k+1,s,S[0],base)
            if best is None or rec < best:
                best = rec
    if a == example:
        print("example (lambda,mu), strict chains, independent linear term:",
              (a,example_inner),tuple(chain_example[:sum(a)-sum(example_inner)]),
              F(lin[idx[example_inner]],D))
        print("example empty minors, weights, suffixes, base:",empty_C,weights,S,base)
print("all nonempty intervals, negative actual, first negative:",
      all_nonempty,neg_actual,first_negative)
print("free-source pairs, zero actual, convex-formula mismatches, first mismatch:",
      free_pairs,zeros_free,mismatch,first_mismatch)
print("step shapes checked directly, below both endpoints, smallest such (size,lambda,q,Sq,S1,base):",
      step_pairs,lower_than_both,best)
```
