```python
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, factorial

def diagram(p):
    return {(i, j) for i, length in enumerate(p, 1)
            for j in range(i, i + length)}

def partition(D):
    p = tuple(sum(r == i for r, _ in D) for i in range(1, max(r for r, _ in D) + 1)) if D else ()
    assert all(a > b for a, b in zip(p, p[1:])) and diagram(p) == D
    return p

def connected(S):
    seen = {next(iter(S))}
    todo = list(seen)
    while todo:
        i, j = todo.pop()
        for v in ((i-1,j), (i+1,j), (i,j-1), (i,j+1)):
            if v in S and v not in seen:
                seen.add(v)
                todo.append(v)
    return len(seen) == len(S)

def descent_counts(S, A, B):
    cells = sorted(S)  # row-major natural labeling
    n = len(cells)
    index = {x: i for i, x in enumerate(cells)}
    pred = []
    maxima = set(S)
    for i, j in cells:
        lower = {(i-1,j), (i,j-1)} & S
        pred.append(sum(1 << index[x] for x in lower))
        maxima -= lower
    assert {cells[x] for x in range(n) if not pred[x]} == A and maxima == B

    # Store a polynomial at base 2**bits. Even the total number of
    # partial extensions of a fixed ideal is at most n!, so no carries.
    bits = factorial(n).bit_length()
    layer = {0: {-1: 1}}
    for _ in range(n):
        nxt = {}
        for mask, ends in layer.items():
            for x, need in enumerate(pred):
                bit = 1 << x
                if mask & bit or need & ~mask:
                    continue
                total = sum(v << (bits if last > x else 0)
                            for last, v in ends.items())
                nxt.setdefault(mask | bit, {})[x] = total
        layer = nxt
    value = sum(layer[(1 << n)-1].values())
    H = []
    while value:
        H.append(value & ((1 << bits)-1))
        value >>= bits
    return H

@cache
def scaled_integral(n, h, j):
    # Expand (1-2x)^a and integrate each x^p (1-x)^q exactly.
    a = n-h-2*j
    q = h-1+j
    return sum(comb(a,r)*(-2)**r * factorial(j+r)*factorial(q)
               * (factorial(n)//factorial(j+r+q+1)) for r in range(a+1))

@cache
def binomial_numerator(n, d):
    # Descending-binomial basis term multiplied by n!.
    v = [1]
    for b in range(-d, n-d):
        v = [x*b+y for x, y in zip(v+[0], [0]+v)]
    return v

def run(W, k, rank, rows):
    A = {(i,rank-i) for i in rows}
    B = {(i+k,j+k) for i,j in A}
    T = {(i,j) for i in range(1,W+1) for j in range(i,W+1)}
    assert A <= T and B <= T
    outer = {(i,j) for i,j in T if any(i<=a and j<=b for a,b in B)}
    S = {(i,j) for i,j in outer if any(i>=a and j>=b for a,b in A)}
    lam, mu = partition(outer), partition(outer-S)
    n, h = len(S), 2*k+1
    m = n-h
    H = descent_counts(S, A, B)
    assert len(H) == m+1 and H == H[::-1] and H[0] == 1
    residual = H[:]
    even = odd = 0
    for j in range(m//2+1):
        g = residual[j]
        assert g >= 0
        for r in range(m-2*j+1):
            residual[j+r] -= g*comb(m-2*j,r)
        I = scaled_integral(n,h,j)
        assert I > 0
        if j % 2:
            odd += g*I
        else:
            even += g*I
    assert not any(residual)
    direct = sum((-1)**d*v*factorial(d)*factorial(n-1-d)
                 for d,v in enumerate(H))
    coeff = [sum(v*b for v,b in zip(H,col))
             for col in zip(*(binomial_numerator(n,d) for d in range(len(H))))]
    assert even-odd == direct == coeff[1] and coeff[0] == 0
    return dict(W=W,k=k,rows=rows,n=n,lam=lam,mu=mu,H=H,conn=connected(S),
                slope=Fraction(direct,factorial(n)),ratio=Fraction(odd,even),
                E=Fraction(even,factorial(n)),O=Fraction(odd,factorial(n)),
                neg=[(i,Fraction(a,factorial(n))) for i,a in enumerate(coeff) if a<0],
                zeros=[i for i in range(1,n+1) if coeff[i]==0])

def strict_check(s):
    # Enumerate intermediate strict partitions directly, independently
    # of the last-label DP. One zeta sweep adds cells in row-major order.
    lam, mu = s['lam'], s['mu']
    lo = mu + (0,)*(len(lam)-len(mu))
    nodes = []
    def visit(p):
        i = len(p)
        if i == len(lam):
            nodes.append(p)
            return
        hi = min(lam[i], max(0,p[-1]-1)) if i else lam[0]
        for x in range(lo[i],hi+1):
            visit(p+(x,))
    visit(())
    idx = {p:i for i,p in enumerate(nodes)}
    edges = defaultdict(list)
    for a,p in enumerate(nodes):
        for i,x in enumerate(p):
            if x == lam[i] or (i and p[i-1] <= x+1):
                continue
            b = idx[p[:i]+(x+1,)+p[i+1:]]
            edges[i,i+x].append((a,b))
    buckets = [edges[key] for key in sorted(edges)]
    v = [0]*len(nodes)
    v[idx[lo]] = 1
    c = []
    n, H = s['n'], s['H']
    for r in range(1,n+1):
        w = v.copy()
        for bucket in buckets:
            for a,b in bucket:
                w[b] += w[a]
        v = [y-x for x,y in zip(v,w)]
        c.append(v[idx[lam]])
        assert c[-1] == sum(y*comb(n-1-d,n-r) for d,y in enumerate(H)
                            if n-1-d >= n-r)
    assert sum(Fraction((-1)**(r-1)*v,r) for r,v in enumerate(c,1)) == s['slope']
    print("STRICT CHECK", s['W'], s['k'], s['rows'], "ideals",len(nodes),
          "c1,c2,cn",c[0],c[1],c[-1], flush=True)
    if s['neg']:
        print("COUNTEREXAMPLE",lam,mu,s['neg'],"strict chain vector",c,flush=True)

results = []
for W in (13,15):
    for k in (3,4):
        rank = W+1-k
        end = rank//2
        group = []
        for count in range(1,end-2+1):
            if count == end-2:
                continue
            for inside in combinations(range(2,end),count):
                group.append(run(W,k,rank,(1,)+inside+(end,)))
        assert len(group) == 2**(end-2)-2
        results.extend(group)
        con = [s for s in group if s['conn']]
        dis = [s for s in group if not s['conn']]
        print("GROUP W,k",W,k,"connected",len(con),"disconnected",
              [(s['rows'],str(s['slope'])) for s in dis],flush=True)
        for label,key,op in [('min slope','slope',min),('max slope','slope',max),
                             ('closest cancellation','ratio',max)]:
            v = op(s[key] for s in con)
            print(label,str(v),"at retained rows",[s['rows'] for s in con if s[key]==v],
                  flush=True)
        for size in sorted({len(s['rows']) for s in con}):
            sub = [s for s in con if len(s['rows'])==size]
            print("retained",size,"slope range",str(min(s['slope'] for s in sub)),
                  str(max(s['slope'] for s in sub)),flush=True)

con = [s for s in results if s['conn']]
print("ALL",len(results),"connected",len(con),"nonconstant coefficients",
      sum(s['n'] for s in results),"negative",sum(len(s['neg']) for s in results),
      "zero",sum(len(s['zeros']) for s in results),
      "connected zeros",sum(len(s['zeros']) for s in con),flush=True)
best = max(s['ratio'] for s in con)
least = min(s['slope'] for s in con)
for s in results:
    if s['neg'] or (s['conn'] and (s['ratio']==best or s['slope']==least)):
        print("EXTREMAL", {key:s[key] for key in
              ('W','k','rows','n','lam','mu','slope','E','O','ratio')},flush=True)
        strict_check(s)
```
