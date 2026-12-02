```python
from functools import cache
from itertools import product
from math import comb

# A flag is specified by its positive rank jumps. Splits retain multiplicity:
# different interleavings can give the same two compressed projections.
@cache
def splits(z):
    return tuple((tuple(v for v in a if v),
                  tuple(u-v for u,v in zip(z,a) if u != v))
                 for a in product(*(range(u+1) for u in z)))

def U(d,n): return ("U",d,n)
def P(q): return ("P",q)
def X(a,b): return ("X",a,b)
def T(k,a): return ("T",k,a)

@cache
def active(n,m,z):
    # m specified, labelled line blocks, each nonbottom at the last flag rank.
    if m == 0:
        return int(not z)
    if not m <= sum(z) <= 2*m:
        return 0
    return sum((n if a[0] == 1 else 1)*active(n,m-1,b)
               for a,b in splits(z) if 1 <= sum(a) <= 2)

@cache
def flags(M,z):
    if not z:
        return 1
    k = sum(z)
    tag = M[0]
    if tag == "U":
        _,d,n = M
        if k > d:
            return 0
        count = 1
        for jump in (z[:-1] if k == d else z):
            count *= comb(n,jump)
            n -= jump
        return count
    if tag == "P":
        q = M[1]
        if k > 3:
            return 0
        lower = z[:-1] if k == 3 else z
        return (1, q*q+q+1, (q*q+q+1)*(q+1))[len(lower)]
    if tag == "X":
        return sum(flags(M[1],a)*flags(M[2],b) for a,b in splits(z))
    if tag == "T":
        return 0 if k > M[1] else flags(M[2],z[:-1] if k == M[1] else z)
    assert tag == "L" and k <= 6
    _,n,b = M
    return sum(comb(b,m)*active(n,m,z) for m in range(1,min(k,b)+1))

# Compute H* directly. With A=(zeta^rev)^sgn, B=zeta^sgn,
# H*=C^{-1}A, C=(B-xA)/(1-x). In the strict-chain inverse, combine
# the contribution stopping at the last proper flat with that going on to
# the top. In rank 7 the weight is (-1)^len(z) [7-sum(z)] prod [jump+1],
# where [k]=1+x+...+x^(k-1).
def times_bracket(p,k):
    return [sum(p[j] for j in range(max(0,i-k+1),min(i+1,len(p))))
            for i in range(len(p)+k-1)]

weights = {}
for mask in range(64):
    ranks = [0]+[k for k in range(1,7) if mask & (1<<(k-1))]
    z = tuple(v-u for u,v in zip(ranks,ranks[1:]))
    w = [(-1)**len(z)]
    for jump in z:
        w = times_bracket(w,jump+1)
    w = times_bracket(w,7-sum(z))
    a = w[0]
    b = w[1]-6*a
    c = w[2]-15*a-4*b
    d = w[3]-20*a-6*b-2*c
    weights[z] = (a,b,c,d)

def gamma(M):
    counts = {z:flags(M,z) for z in weights}
    return tuple(sum(counts[z]*w[h] for z,w in weights.items()) for h in range(4))

def separators(g):
    a,b,c,d = g
    return a, -1000*a+100*b-10*c+d, a-b+c-d, d

def run(name,build,base,degrees,g0):
    grid = list(product(*(range(d+1) for d in degrees)))
    tab = {k:gamma(build(*(x+y for x,y in zip(base,k)))) for k in grid}
    assert tab[grid[0]] == g0
    for axis,deg in enumerate(degrees):
        for order in range(1,deg+1):
            for k in reversed(grid):
                if k[axis] >= order:
                    p = k[:axis]+(k[axis]-1,)+k[axis+1:]
                    tab[k] = tuple(x-y for x,y in zip(tab[k],tab[p]))
    print(name, "base signs (G(0), -1000G(-1/10), G(-1), leading):", separators(g0))
    V = [separators(g) for g in tab.values()]
    print("  (negative, zero, positive, smallest positive) Newton coefficients per column:",
          [(sum(v<0 for v in col),col.count(0),sum(v>0 for v in col),
            min(v for v in col if v>0)) for col in zip(*V)], flush=True)
    return all(v>=0 for row in V for v in row) and min(V[0])>0

assert gamma(U(7,7)) == (1,114,720,272)
cases = [
    ("nested", lambda a,b,c:T(7,X(T(4,X(U(2,a),U(3,b))),U(4,c))),
     (3,4,5),(1,2,3),(206,14527,67214,19857)),
    ("two rank-four blocks", lambda a,b:T(7,X(U(4,a),U(4,b))),
     (4,4),(3,3),(7,699,3986,1385)),
    ("repeated lines", lambda n,b:("L",n,b),
     (2,4),(6,6),(7,699,3986,1385)),
    ("mixed planes", lambda q,n:T(7,X(X(P(q),P(q)),T(3,X(U(2,n),U(2,n))))),
     (2,2),(6,2),(1660,84056,322137,82470))
]
out = [run(*case) for case in cases]
print("Common root intervals (-infinity,-1), (-1,-1/10), (-1/10,0) certified:", out)
```
