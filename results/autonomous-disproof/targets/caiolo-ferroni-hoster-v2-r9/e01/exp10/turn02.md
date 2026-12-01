```python
from math import factorial
from time import monotonic

# A square-free degree-d polynomial with d certified sign changes on
# (-infinity,0) necessarily has full Sturm count. Use this cheaper exact
# test for large rows; retain the first unresolved row for explicit Sturm.
def probe(g, e, j, m):
    # Evaluate at t = -(m+j)*2**e/m, clearing a positive denominator.
    num = m + j
    s = (m.bit_length() - 1) - e
    if s < 0:
        num <<= -s
        s = 0
    else:
        z = min(s, (num & -num).bit_length() - 1)
        num >>= z
        s -= z
    v = g[-1]
    shift = 0
    for a in reversed(g[:-1]):
        shift += s
        v = (a << shift) - num*v
    return (v > 0) - (v < 0)

def full_count(g, n):
    d = len(g)-1
    exps = [a.bit_length()-b.bit_length() for a,b in zip(g,g[1:])]
    lo, hi = min(exps)-1, max(exps)+1
    for scale in (1, 2, 4, 8, 16):
        prev, count = 1, 0  # t=0
        for e in range(lo, hi+1):
            den = 16 + e*e
            need = (scale*4*n + den-1)//den
            m = 1 << (need-1).bit_length()
            for j in range(m):
                sig = probe(g, e, j, m)
                if sig:
                    count += sig != prev
                    prev = sig
        count += prev != (-1)**d  # t -> -infinity
        assert count <= d
        if count == d:
            return count, scale
    return count, None

start = monotonic()
U = [[], [1]]
stir = [0, 1]
pascal = [[1]]
last = None
max_scale = 0
for n in range(2, 601):
    D = n-2
    if D:
        row = pascal[-1]
        pascal.append([1] + [a+b for a,b in zip(row,row[1:])] + [1])
    stir = [0] + [stir[k-1] + (n-1)*(stir[k] if k<n else 0)
                  for k in range(1,n+1)]
    h = [0]*(D+1)
    diff = [0]*(D+2)
    for k in range(1,n):
        c, gap = stir[k], n-k
        for j,v in enumerate(U[k]):
            w = c*v
            h[j] += w
            if gap >= 2:
                diff[j+1] += w
                diff[j+gap] -= w
    acc, u = 0, []
    for j in range(D+1):
        acc += diff[j]
        u.append(acc)
        h[j] += acc
    U.append(u)
    assert h == h[::-1] and h[0] == factorial(n-1)
    d = D//2
    residual = h[:d+1]
    g = []
    for j in range(d+1):
        a = residual[j]
        g.append(a)
        row = pascal[D-2*j]
        for i in range(1,d-j+1):
            residual[j+i] -= a*row[i]
    assert all(v>0 for v in g)
    if n==8:
        assert g == [5040,147518,416724,85680]
    if n<9:
        continue
    count, scale = full_count(g,n)
    if scale is None:
        print("FIRST ROW REQUIRING STURM (grid alone is inconclusive):", n,
              "grid count", count, "degree", d, "gamma ascending", g, flush=True)
        break
    last = (n,d,count)
    max_scale = max(max_scale,scale)
    if n==9 or n%50==0:
        print("N, degree, certified distinct negative roots:", last,
              "max grid scale so far", max_scale, "seconds",
              round(monotonic()-start,1), flush=True)
    if monotonic()-start > 225:
        break
print("Contiguous full counts starting at 9; final (N, degree, count):", last,
      "largest grid scale used:", max_scale)
```
