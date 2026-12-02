```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import factorial

# Each branch is an unordered rooted tree with at most two children.
children, size, unary, aut, branch_id, by_size = [], [], [], [], {}, {}
def add(ch):
    branch_id[ch] = len(children)
    children.append(ch)
    size.append(1 + sum(size[i] for i in ch))
    unary.append(int(len(ch) == 1) + sum(unary[i] for i in ch))
    a = 2 if len(ch) == 2 and ch[0] == ch[1] else 1
    for i in ch:
        a *= aut[i]
    aut.append(a)

for s in range(1, 12):
    start = len(children)
    if s == 1:
        add(())
    else:
        for i in by_size[s-1]:
            add((i,))
        for a in range(1, (s-1)//2 + 1):
            b = s-1-a
            for i in by_size[a]:
                for j in by_size[b]:
                    if i <= j:
                        add((i, j))
    by_size[s] = range(start, len(children))

def trees(n):
    # Odd order gives a unique centroid; all of its branches have size <= n//2.
    # W is the sum, over edges, of s_e*(n-s_e).
    h = n//2
    w = []
    for i, ch in enumerate(children):
        w.append(size[i]*(n-size[i]) + sum(w[j] for j in ch))
    for i in by_size[h]:
        for j in range(i, by_size[h].stop):
            k = 1 + unary[i] + unary[j]
            if k != n-2:  # exclude the path, the only tree of smaller maximum degree
                yield (i,j), k, w[i]+w[j], aut[i]*aut[j]*(1+(i==j))
    for a in range(1, h+1):
        for b in range(a, h+1):
            c = n-1-a-b
            if not b <= c <= h:
                continue
            for i in by_size[a]:
                for j in range(max(i, by_size[b].start), by_size[b].stop):
                    for z in range(max(j, by_size[c].start), by_size[c].stop):
                        m = 6 if i == z else 2 if i == j or j == z else 1
                        yield ((i,j,z), unary[i]+unary[j]+unary[z],
                               w[i]+w[j]+w[z], m*aut[i]*aut[j]*aut[z])

def greedy_key(n, k):
    b = (n-k-2)//2
    degrees = [3]*b + [2]*k + [1]*(b+2)
    adj = [[] for _ in degrees]
    nxt = 1
    for i, d in enumerate(degrees):
        for _ in range(d-int(i != 0)):
            adj[i].append(nxt)
            adj[nxt].append(i)
            nxt += 1
    assert nxt == n
    def shape(v, p):
        return tuple(sorted(shape(u,v) for u in adj[v] if u != p))
    def order(t):
        return 1 + sum(map(order,t))
    def encode(t):
        return branch_id[tuple(sorted(map(encode,t)))]
    for v in range(n):
        t = shape(v,-1)
        if max(map(order,t)) <= n//2:
            return tuple(sorted(map(encode,t)))
    raise AssertionError("missing centroid")

def parents(key):
    p = [-1]
    def attach(i, v):
        u = len(p)
        p.append(v)
        for j in children[i]:
            attach(j,u)
    for i in key:
        attach(i,0)
    return p

def mul(p, x):
    s = x.copy()
    for i in range(len(p)-1, 0, -1):
        s[p[i]] += s[i]
    y = [sum(s)-s[0]]
    for i in range(1,len(p)):
        y.append(y[p[i]] + s[0] - 2*s[i])
    return y

def bounds(x,y):
    lo = hi = 0
    for i in range(1,len(x)):
        if y[i]*x[lo] < y[lo]*x[i]:
            lo = i
        if y[i]*x[hi] > y[hi]*x[i]:
            hi = i
    return Fraction(y[lo],x[lo]), Fraction(y[hi],x[hi])

@lru_cache(maxsize=512)
def tight(key):
    p = parents(key)
    x = [1]*len(p)
    for _ in range(96):
        x = mul(p,x)
    return bounds(x,mul(p,x))

@lru_cache(maxsize=32)
def charpoly(key):
    import sympy as sp
    p = parents(key)
    n = len(p)
    cols = [mul(p,[int(i == j) for i in range(n)]) for j in range(n)]
    return sp.Matrix(cols).T.charpoly("z").as_poly()

def compare(t, ref):
    lr, ur = tight(ref)
    p = parents(t)
    x = [1]*len(p)
    for r in range(97):
        y = mul(p,x)
        if r in (1,3,7,15,31,63,96):
            if all(a*ur.denominator > b*ur.numerator for a,b in zip(y,x)):
                return 1,r
            if all(a*lr.denominator < b*lr.numerator for a,b in zip(y,x)):
                return -1,r
        x = y
    import sympy as sp
    # Simultaneous isolation identifies which polynomial(s) own the largest root.
    _, owners = sp.polys.polytools.intervals([charpoly(t),charpoly(ref)])[-1]
    return int(0 in owners)-int(1 in owners), "isolation"

def window(l,u):
    scale = 10**8
    return (l.numerator*scale//l.denominator,
            -((-u.numerator*scale)//u.denominator))

def run(n):
    C = greedy_key(n,1)  # root has 3 children; fill other slots in BFS order
    lc,uc = tight(C)
    def cutoff(u):
        return n*u.numerator//(2*u.denominator)
    counts, labeled, seeds = Counter(), Counter(), {}
    seen_c = 0
    nf = factorial(n)
    for t,k,w,a in trees(n):
        counts[k] += 1
        labeled[k] += nf//a
        if t == C:
            seen_c += 1
        elif k not in seeds or w < seeds[k][0]:
            seeds[k] = (w,t)
    assert seen_c == 1
    assert set(counts) == set(range(1,n-3,2))
    for k in counts:
        b = (n-k-2)//2
        expected = (nf*factorial(n-2) //
                    (factorial(b)*factorial(k)*factorial(b+2)*2**b))
        assert labeled[k] == expected, (n,k,labeled[k],expected)

    winners = {k:[t] for k,(_,t) in seeds.items()}
    limits = {k:cutoff(tight(ts[0])[1]) for k,ts in winners.items()}
    c_lim = cutoff(uc)
    checks, anomalies = Counter(), []
    for t,k,w,_ in trees(n):
        if t == C:
            continue
        if w > c_lim:
            checks["mean"] += 1
        else:
            sign,method = compare(t,C)
            checks[method] += 1
            if sign <= 0:
                anomalies.append((sign, parents(t)[1:], window(*tight(t))))
        # Separate competition per bucket, even for trees rejected against C.
        if w <= limits[k] and t != winners[k][0]:
            sign,_ = compare(t,winners[k][0])
            if sign < 0:
                winners[k] = [t]
                limits[k] = cutoff(tight(t)[1])
            elif sign == 0:
                winners[k].append(t)
    assert sum(checks.values()) == sum(counts.values())-1
    print("ORDER",n,"total",sum(counts.values()),"C window",window(lc,uc),
          "vs C",dict(checks),"ties or reversals",len(anomalies), flush=True)
    for item in anomalies[:3]:
        print("ANOMALY",item)
    print("k, bucket count including C, certified rival-minus-C window in 1e-8 units, rival")
    for k,ts in sorted(winners.items()):
        g = greedy_key(n,k)
        for t in ts:
            l,u = tight(t)
            print(k,counts[k],window(l-uc,u-lc),
                  "G" if t == g else parents(t)[1:])
    print(flush=True)

for n in (19,21,23):
    run(n)
```
