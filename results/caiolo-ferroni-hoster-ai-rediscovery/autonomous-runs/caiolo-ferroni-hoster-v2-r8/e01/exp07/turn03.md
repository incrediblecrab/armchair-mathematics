```python
from fractions import Fraction
from math import factorial
from time import monotonic

# Independent computation from Theorem 4.9. Label a partition merge by
# the larger of the two block minima. The labels form a permutation of
# 2,...,n. If digit k counts smaller labels to its right, that merge has
# k+1 choices. Reading these digits backwards, a weak decrease records
# an ascent of the original labels. Such steps must be nonconsecutive
# and cannot be the first step.
N = 448
bound = factorial(N) * factorial(N-1) // (1 << (N-1))
width = (bound.bit_length()+7)//8
shift = 8*width

def unpack(p, d):
    raw = memoryview(p.to_bytes(width*(d+1), "little"))
    return [int.from_bytes(raw[i*width:(i+1)*width], "little") for i in range(d+1)]

def certificate(g):
    d = len(g)-1
    hi = g[-1]
    descending = g[-2::-1]
    exps = [a.bit_length()-b.bit_length() for a,b in zip(g,g[1:])]
    values = {}
    for refinement in range(7):
        for e in range(min(exps)-2, max(exps)+3):
            density = max(1, (2**refinement)*(2*d)//(2+abs(e))**2)
            k = (density-1).bit_length()
            s = e-k
            for u in range(1 << k, 2 << k):
                point = Fraction(u << max(s,0), 1 << max(-s,0))
                if point in values:
                    continue
                v = hi
                if s < 0:
                    sh = -s
                    for a in descending:
                        v = (a << sh) - u*v
                        sh -= s
                else:
                    t = u << s
                    for a in descending:
                        v = a - t*v
                values[point] = (v > 0) - (v < 0)
        signs = [1] + [values[t] for t in sorted(values) if values[t]] + [(-1)**d]
        count = sum(x != y for x,y in zip(signs, signs[1:]))
        if count == d:
            return count, refinement
    return count, None

# A[k] counts words ending in digit k with a strict increase;
# C[k] counts all allowed words ending in k. Pack the coefficients
# in base 2**shift, larger than the total number of maximal chains.
A, C = [0,2], [0,2]
start = monotonic()
cases = roots = max_refinement = 0
for r in range(3, N):
    n = r+1
    suffix_A, prefix_C = sum(A), 0
    A.append(0)
    C.append(0)
    for k in range(r):
        old_A, old_C = A[k], C[k]
        A[k] = (k+1)*prefix_C
        C[k] = A[k] + (((k+1)*suffix_A) << shift)
        suffix_A -= old_A
        prefix_C += old_C
    if n in (8,9,10) or n > 192:
        g = unpack(sum(C), (n-2)//2)
        assert g[0] == factorial(n-1) and min(g) > 0
        if n == 8:
            assert g == [14*a for a in (360,10537,29766,6120)]
        elif n == 9:
            assert g == [40320,2055688,10985234,7418160]
        elif n == 10:
            assert g == [362880,31207080,285900390,424581660,56246400]
            print("Independent exact coefficient controls K8, K9, K10 agree.", flush=True)
        else:
            count, level = certificate(g)
            if level is None:
                print("Grid unresolved: n =", n, "sign changes =", count,
                      "degree =", len(g)-1, "(not a counterexample)", flush=True)
                break
            cases += 1
            roots += count
            max_refinement = max(max_refinement, level)
            if n == 193 or n % 32 == 0:
                print("Certified through", n, "new cases", cases, "new distinct roots", roots,
                      "seconds", round(monotonic()-start,1), flush=True)
    if monotonic()-start > 225:
        break
print("Certified contiguous extension: cases", cases, "last certified n", 192+cases,
      "summed distinct negative gamma roots", roots, "maximum grid refinement", max_refinement,
      flush=True)
```
