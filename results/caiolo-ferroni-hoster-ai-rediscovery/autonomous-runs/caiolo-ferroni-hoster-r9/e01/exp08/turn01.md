```python
from itertools import product
from functools import cache
from math import comb, factorial, prod
from sympy.polys.rings import ring
from sympy import QQ

# Each row counts lower flats of each type inside ONE upper flat.
def table(types, top, rank, count, cap):
    r = min(cap, rank(top))
    items = sorted((rank(t), t) for t in types if rank(t) < r) + [(r, top)]
    ranks, rows = [], []
    for j, (d, t) in enumerate(items):
        row = {j: 1}
        for i, (e, u) in enumerate(items[:j]):
            if e < d and (v := count(t, u)):
                row[i] = v
        ranks.append(d)
        rows.append(row)
    return ranks, rows

def uniform(d, b):
    return table(range(d+1), d, lambda j: j,
                 lambda j,i: comb(b if j == d else j, i), d)

@cache
def gaussian(j, i, q):
    if i < 0 or i > j: return 0
    if i == 0 or i == j: return 1
    return gaussian(j-1, i-1, q) + q**i * gaussian(j-1, i, q)

def pg(d, q):
    return table(range(d+1), d, lambda j: j, lambda j,i: gaussian(j,i,q), d)

def capped_sum(A, B, cap):
    a, L = A
    b, M = B
    return table(product(range(len(a)), range(len(b))), (len(a)-1,len(b)-1),
                 lambda t: a[t[0]] + b[t[1]],
                 lambda t,u: L[t[0]].get(u[0],0) * M[t[1]].get(u[1],0), cap)

def lines(k, n, cap):
    # A type is (number of singleton components, number of full components).
    def count(t, u):
        s,f = t
        p,j = u
        if j > f: return 0
        return comb(f,j)*sum(comb(f-j,h)*n**h*comb(s,p-h)
                             for h in range(max(0,p-s), min(p,f-j)+1))
    return table(((s,f) for f in range(min(k,cap//2)+1)
                  for s in range(min(k-f,cap-2*f)+1)),
                 (0,k), lambda t: t[0]+2*t[1], count, cap)

def gamma(P):
    ranks, rows = P
    flags = []
    for j, d in enumerate(ranks):
        F = [1] + [0]*((1 << max(0,d-1))-1)
        for i, c in rows[j].items():
            if i == 0 or i == j: continue
            bit = 1 << (ranks[i]-1)
            for mask, v in enumerate(flags[i]):
                F[bit | mask] += c*v
        flags.append(F)
    h = flags[-1][:]
    r = ranks[-1]
    for i in range(r-1):
        for m in range(1 << (r-1)):
            if m & (1 << i): h[m] -= h[m ^ (1 << i)]
    g = [0]*((r-1)//2+1)
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[(len(h)-1) ^ s]
    return tuple(g)

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def distinguished(k,n,m):
    return gamma(capped_sum(lines(k,n,6),uniform(2,m),6))

def nested(a,b,c):
    return gamma(capped_sum(capped_sum(uniform(2,a),uniform(3,b),4),
                            uniform(4,c),7))

def twopg(q,s):
    return gamma(capped_sum(pg(4,q),pg(4,s),6))

def hyper(q,p):
    return gamma(capped_sum(pg(5,q),uniform(min(6,p),p),6))

def interpolate(label, fn, names, base, degrees):
    R, *X = ring(names, QQ)
    grid = list(product(*(range(d+1) for d in degrees)))
    vals = {u:fn(*(a+b for a,b in zip(u,base))) for u in grid}
    first = vals[grid[0]]
    print(label, "base",base,"gamma",first,"Delta",disc(first),flush=True)
    for j in range(len(X)):
        old = vals
        vals = {}
        for u in grid:
            terms = [(((-1)**(u[j]-i))*comb(u[j],i), old[u[:j]+(i,)+u[j+1:]])
                     for i in range(u[j]+1)]
            vals[u] = tuple(sum(c*g[h] for c,g in terms) for h in range(len(first)))
    weights = []
    for x, d in zip(X,degrees):
        w = [R.one]
        for j in range(d):
            w.append(w[-1]*(x-j)*QQ(1,j+1))
        weights.append(w)
    G = [R.zero for _ in first]
    for u,v in vals.items():
        w = prod(weights[j][i] for j,i in enumerate(u))
        for h,c in enumerate(v): G[h] += c*w
    for u in [tuple(d+2 for d in degrees),tuple(2*d+1 for d in degrees)]:
        check = tuple(sum(c*prod(t**e for t,e in zip(u,mon)) for mon,c in g.items())
                      for g in G)
        assert check == fn(*(a+b for a,b in zip(u,base))), (label,u,check)
    D = disc(G)
    neg = [(mon,str(v)) for mon,v in D.items() if v < 0]
    print(label,"shifted discriminant: terms",len(D),"degrees",
          tuple(max(mon[i] for mon in D) for i in range(len(X))),
          "constant",str(D.get((0,)*len(X),0)),"min coefficient",str(min(D.values())),
          "negative coefficients",len(neg),neg[:4],flush=True)

assert gamma(uniform(3,4)) == (3,5)
assert disc(twopg(2,2)) == 24675297088

# A flag at cap 6 uses at most five ordinary line factors in proper flats.
# A uniform block uses its size parameter only upon leaving its full flat.
# Total Gaussian degree on a flag in a rank-d block is at most binom(d,2).
interpolate("distinguished", distinguished, "K,N,M", (2,2,2), (5,5,1))
interpolate("nested", nested, "A,B,C", (2,3,4), (1,2,3))
interpolate("two_PG", twopg, "Q,S", (2,2), (6,6))
interpolate("PG_hyperplane", hyper, "Q,P", (2,1), (10,5))
```
