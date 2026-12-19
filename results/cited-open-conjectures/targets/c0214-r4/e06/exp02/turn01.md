```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import factorial, lcm, prod
import numpy as np

def cells(p):
    return {(i, j) for i, a in enumerate(p) for j in range(i, i + a)}

def dilate(p, s):
    # The s expanded rows of a row of length a end in the same column.
    return tuple(s*a - h for a in p for h in range(s))

def seed_list(w):
    parts = [tuple(a for a in range(w, 0, -1) if m & (1 << (a-1)))
             for m in range(1 << w)]
    diagrams = {p: cells(p) for p in parts}
    result = []
    for A in parts:
        if not A or A[0] != w:
            continue
        for B in parts:
            if not diagrams[B] <= diagrams[A]:
                continue
            D = diagrams[A] - diagrams[B]
            if len(D) > 10 or sum(i == j for i, j in D) < 2:
                continue
            if sum((i-1, j) not in D and (i, j-1) not in D for i, j in D) < 2:
                continue
            if sum((i+1, j) not in D and (i, j+1) not in D for i, j in D) < 2:
                continue
            result.append((A, B))
    return result

def connected(D):
    pending = [next(iter(D))]
    seen = set(pending)
    while pending:
        i, j = pending.pop()
        for v in ((i-1,j), (i+1,j), (i,j-1), (i,j+1)):
            if v in D and v not in seen:
                pending.append(v)
                seen.add(v)
    return len(seen) == len(D)

@cache
def row_table(w):
    # Column m is the decreasing sequence of parts encoded by bitmask m.
    masks = np.arange(1 << w)
    rows = np.zeros((w+1, len(masks)), dtype=np.int8)
    length = np.zeros(len(masks), dtype=np.intp)
    for a in range(w, 0, -1):
        ids = masks[(masks & (1 << (a-1))) != 0]
        rows[length[ids], ids] = a
        length[ids] += 1
    return rows

def chains(A, B):
    w = A[0]
    rows = row_table(w)
    lo = np.array(B + (0,)*(w-len(B)), dtype=np.int8)
    hi = np.array(A + (0,)*(w-len(A)), dtype=np.int8)
    masks = np.flatnonzero(np.all((lo[:, None] <= rows[:w]) &
                                  (rows[:w] <= hi[:, None]), axis=0))
    index = np.full(1 << w, -1, dtype=np.intp)
    index[masks] = np.arange(len(masks))
    local = rows[:, masks]
    edges = []
    # In row-major cell order, each subideal reaches a given superideal
    # by exactly one path of additions in this order.
    for i, a in enumerate(A):
        for r in range(int(lo[i])+1, a+1):
            ok = local[i] == r
            if r > 1:
                ok &= local[i+1] < r-1
            dst = np.flatnonzero(ok)
            decrement = 1 if r == 1 else 1 << (r-2)
            src = index[masks[dst] - decrement]
            assert len(dst) and np.all(src >= 0)
            edges.append((dst, src))
    n = sum(A)-sum(B)
    assert len(edges) == n
    v = np.zeros(len(masks), dtype=object)
    v[0] = 1
    c = [0]
    for k in range(1, n+1):
        u = v.copy()
        for dst, src in edges:
            u[dst] += u[src]
        u -= v                       # strict, not necessarily covering
        c.append(int(u[-1]))
        v = u
    assert c[1] == 1 and c[-1] > 0
    assert 2*c[1] + (c[2] if n >= 2 else 0) == len(masks)
    return c

def coefficients(c):
    # Integer monomial coefficients of n! P, using falling-factorial Horner.
    n = len(c)-1
    f = factorial(n)
    p = [c[n]]
    for k in range(n-1, -1, -1):
        p = [c[k]*(f//factorial(k)) - k*p[0]] + [
            p[j-1] - k*p[j] for j in range(1, len(p))
        ] + [p[-1]]
    L = lcm(*range(1, n+1))
    z = sum((1 if k % 2 else -1)*(L//k)*c[k] for k in range(1, n+1))
    assert p[0] == 0 and sum(p) == f and p[1]*L == z*f
    return p, Fraction(z, L), z

for s in (3, 4):
    T = dilate((2, 1), s)
    w = 2*s
    assert T == tuple(range(w, 0, -1))
    p, slope, _ = coefficients(chains(T, ()))
    num, den = [1], 1
    for i in range(1, w+1):
        for j in range(i, w+1):
            a = i+j-2
            num = [a*num[0]] + [num[k-1]+a*num[k] for k in range(1,len(num))] + [num[-1]]
            den *= a+1
    assert [x*den for x in p] == [x*factorial(sum(T)) for x in num]
    print("staircase control", w, "all coefficients match; slope", slope, flush=True)

anchors = {4: ((4,2,1),(2,)), 5: ((5,3,2),(2,))}
out = defaultdict(list)
for w in (4, 5):
    seeds = seed_list(w)
    assert anchors[w] in seeds
    seeds.sort(key=lambda pair: (pair != anchors[w], pair))
    print("width", w, "eligible seed intervals", len(seeds), flush=True)
    for s in ((3,4) if w == 4 else (3,)):
        for A, B in seeds:
            X, Y = dilate(A,s), dilate(B,s)
            D = cells(A)-cells(B)
            E = cells(X)-cells(Y)
            assert E == {(i,j) for i in range(w*s) for j in range(i,w*s)
                         if (i//s,j//s) in D}
            c = chains(X,Y)
            p, slope, z = coefficients(c)
            conn = connected(E)
            signs = Counter((x > 0)-(x < 0) for x in p[1:])
            out[w,s].append((slope,A,B,len(E),conn,signs))
            if (A,B) == anchors[w]:
                print("anchor", w,s,A,B,"n",len(E),"slope",slope,"scaled",z,flush=True)
            if signs[-1]:
                d = next(k for k in range(1,len(p)) if p[k] < 0)
                print("NEGATIVE", "seed",A,B,"s",s,"expanded",X,Y,"degree",d,
                      "coefficient",Fraction(p[d],factorial(len(E))),
                      "c_1_through_n",c[1:],flush=True)
        print("finished", w,s,flush=True)

def summarize(label, data):
    print(label, "tested", len(data),
          "slopes (connected,sign):", dict(Counter((r[4], (r[0]>0)-(r[0]<0)) for r in data)),
          "all nonconstant coefficient signs:", dict(sum((r[5] for r in data),Counter())))
    for name, subset in (("minimum", data), ("minimum positive", [r for r in data if r[0]>0])):
        if subset:
            v = min(r[0] for r in subset)
            winners = [(r[1],r[2],r[3]) for r in subset if r[0]==v]
            print(name, v, "ties",len(winners), "first (outer,inner,n)", winners[0])

for group, data in out.items():
    summarize(("width,scale",group), data)
for s in (3,4):
    summarize(("scale",s), [r for (w,k),data in out.items() if k==s for r in data])
a = {(r[1],r[2]):r[0] for r in out[4,3]}
print("width-4 slope change, scale 3 to 4, signs:",
      dict(Counter((v>a[A,B])-(v<a[A,B]) for v,A,B,*_ in out[4,4])))
```
