```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb

@cache
def parts3(n):
    return tuple((n-y-z, y, z) for z in range(n//3+1)
                 for y in range(z, (n-z)//2+1))

def scale(a, m):
    return tuple(m*x for x in a)

def lr(a, b, n):
    # Content b=(p,q). Row 1 is all ones; k is the number of twos
    # in row 2, so row 3 has q-k twos. Each feasible k gives one tableau.
    d1, d2, d3 = (x-y for x, y in zip(n, a))
    p, q = b
    if min(d1, d2, d3) < 0 or d1+d2+d3 != p+q:
        return 0
    lo = max(0, q-d3, n[1]-a[0])
    hi = min(d2, q, a[1]+q-n[2], n[1]-n[2], d1, d1+d2-q)
    return max(0, hi-lo+1)

@cache
def first(a, b, m):
    A, B = scale(a, m)+(0,), scale(b, m)
    return tuple((s, u) for s in parts3(sum(A)+sum(B))
                 if (u := lr(A, B, s)))

def terms(a, b, c, t, m):
    C, T = scale(c, m), scale(t, m)
    return [(s, u, v) for s, u in first(a, b, m) if (v := lr(s, C, T))]

def total(rows):
    return sum(u*v for _, u, v in rows)

shapes = [(x,y) for x in range(2,6) for y in range(1,x)]
hist, amplified = Counter(), Counter()
samples = {}
tested = base3 = kept = 0
linear = tuple(2*m+1 for m in range(5))
triangular = tuple(comb(m+2,2) for m in range(5))

for a, b, c in product(shapes, repeat=3):
    for t in parts3(sum(a)+sum(b)+sum(c)):
        tested += 1
        rows1 = terms(a,b,c,t,1)
        if total(rows1) != 3:
            continue
        base3 += 1
        if len(rows1) != 3:
            continue
        assert all(u == v == 1 for _,u,v in rows1)
        kept += 1
        rows2 = terms(a,b,c,t,2)
        h = (1, 3, total(rows2), total(terms(a,b,c,t,3)),
             total(terms(a,b,c,t,4)))
        nr = sum(x > 0 for x in t)
        hist[nr,h] += 1
        old = {scale(s,2) for s,_,_ in rows1}
        new_mult = max((u*v for s,u,v in rows2 if s not in old), default=0)
        amplified[nr,new_mult] += 1
        branch = "linear" if h == linear else "triangular" if h == triangular else "off"
        key = (nr != 3, -new_mult, sum(t), a, b, c, t)
        if branch not in samples or key < samples[branch][0]:
            samples[branch] = (key, a, b, c, t, h)

print("Ordered inputs/outputs tested:", tested, "base count 3:", base3,
      "exactly three unit summands:", kept)
print("Histogram (output rows, H(0)..H(4)) -> cases:", sorted(hist.items()))
print("Histogram (output rows, largest new summand at M=2) -> cases:",
      sorted(amplified.items()))

for branch, (_,a,b,c,t,h) in sorted(samples.items()):
    L = (b[0]+c[0],)*2 + (c[0],)*2 + (0,0)
    N = tuple(x+y for x,y in zip(L,a+b+c))
    print(branch, "alpha,beta,gamma,tau:", a,b,c,t, "L,N:", L,N, "H:", h)
    for m in range(1, 7 if branch == "off" else 3):
        table = terms(a,b,c,t,m)
        print(" M =", m, "H =", total(table), "(theta, first LR, second LR):", table)
        if total(table) not in (2*m+1, comb(m+2,2)):
            print(" COUNTEREXAMPLE SCALE:", m)
            break
```
