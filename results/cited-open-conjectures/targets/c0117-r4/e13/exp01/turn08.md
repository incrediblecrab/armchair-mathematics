```python
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction
from math import factorial, prod
from time import monotonic

# Test a recursive construction of the ordinary coupling. In transposed
# coordinates, couple the smallest k-2 rows by successive conditional
# quantiles. Given these suffixes, only two source rows and three target
# rows remain; solve that last transport exactly, without requiring the
# last two coordinates to use independent quantiles.
start = monotonic()
fac = [factorial(i) for i in range(100)]

def partitions(n, l, cap=None):
    if cap is None:
        cap = n
    if l == 1:
        if 1 <= n <= cap:
            yield (n,)
        return
    for x in range(min(cap, n-l+1), (n+l-1)//l-1, -1):
        for t in partitions(n-x, l-1, x):
            yield (x,)+t

def squared_dimension(t, d):
    z = [v+len(t)-i-1 for i,v in enumerate(t)]
    n = fac[d]*prod(v-w for i,v in enumerate(z) for w in z[i+1:])
    f, rem = divmod(n, prod(fac[v] for v in z))
    assert not rem
    return f*f

def trie(row, free):
    # A node records unnormalized f^2 mass, child nodes, and leaf data.
    root = [0, {}, []]
    for t, w in row:
        node = root
        node[0] += w
        for x in reversed(t[free:]):
            node = node[1].setdefault(x, [0, {}, []])
            node[0] += w
        node[2].append((t[:free], w))
    return root

def leaf(L, R):
    H, J = L[0], R[0]
    D = sum(L[2][0][0])
    A = sorted((x,w) for (p,x),w in L[2])
    lo = A[0][0]
    n = len(A)
    assert A[-1][0] == lo+n-1
    # A target (p,q,r) can use precisely the interval r<=x<=D-q.
    W = [[0]*n for _ in range(n)]
    for (p,q,r), w in R[2]:
        i, j = max(0,r-lo), min(n-1,D-q-lo)
        if i > j:
            return ("empty interval", (p,q,r), (lo,lo+n-1), D)
        W[i][j] += w
    prefix = [0]
    for _,w in A:
        prefix.append(prefix[-1]+w)
    col = [0]*n
    for i in range(n-1,-1,-1):
        z = 0
        for j in range(i,n):
            col[j] += W[i][j]
            z += col[j]
            a = prefix[j+1]-prefix[i]
            if z*H > a*J:
                return ("weighted interval", (lo+i,lo+j), Fraction(z,J),
                        Fraction(a,H))
    assert z == J
    return None

leaf_tests = quantile_cells = 0
def transport(L,R,ls=(),rs=()):
    global leaf_tests, quantile_cells
    if not L[1]:
        assert not R[1]
        leaf_tests += 1
        why = leaf(L,R)
        return (ls,rs,why) if why else None
    aa, bb = sorted(L[1]), sorted(R[1])
    i = j = 0
    H,J = L[0],R[0]
    x,y = L[1][aa[i]][0]*J, R[1][bb[j]][0]*H
    while True:
        a,c = aa[i],bb[j]
        quantile_cells += 1
        if a < c:
            return ls+(a,),rs+(c,),("bottom order",a,c)
        bad = transport(L[1][a],R[1][c],ls+(a,),rs+(c,))
        if bad:
            return bad
        v = min(x,y)
        x -= v
        y -= v
        if not x:
            i += 1
            if i == len(aa):
                assert j == len(bb)-1 and not y
                return None
            x = L[1][aa[i]][0]*J
        if not y:
            j += 1
            y = R[1][bb[j]][0]*H

first = {}
passed = defaultdict(int)
failed = defaultdict(int)
for d in range(3,85):
    if d <= 38:
        widths = range(2,d)
    elif d <= 50:
        widths = range(4,9)
    else:
        widths = (4,5)
    @lru_cache(None)
    def row(k):
        return [(t,squared_dimension(t,d)) for t in partitions(d,k)]
    if d <= 38:
        assert sum(sum(w for t,w in row(k)) for k in range(1,d+1)) == fac[d]
    for k in widths:
        bad = transport(trie(row(k),2),trie(row(k+1),3))
        if bad:
            failed[k] += 1
            kind = bad[-1][0]
            if kind not in first:
                first[kind] = (d,k,bad)
                print("first recursive-construction obstruction:", first[kind],
                      "(not an ordinary Hall failure)", flush=True)
        else:
            passed[k] += 1
    row.cache_clear()
    if d in (24,34,38,50,65,84) or monotonic()-start > 235:
        print("through size",d,"transports passed/obstructed:",
              sum(passed.values()),sum(failed.values()),
              "quantile cells and terminal Hall tests:",quantile_cells,leaf_tests,
              flush=True)
    if monotonic()-start > 235:
        break
print("by width (k, passed, obstructed):",
      [(k,passed[k],failed[k]) for k in sorted(set(passed)|set(failed))])
```
