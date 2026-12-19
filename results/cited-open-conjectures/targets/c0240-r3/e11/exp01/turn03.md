```python
from itertools import combinations, product
from collections import Counter, defaultdict
from math import gcd

O, A, B = (0, 0), (1, 0), (0, 1)
def add(x, y): return (x[0]+y[0], x[1]+y[1])
def sub(x, y): return (x[0]-y[0], x[1]-y[1])
def det(x, y): return x[0]*y[1]-x[1]*y[0]
def norm(x): return max(abs(x[0]), abs(x[1]), abs(sum(x)))
P = ((A, B), (sub(O,A), sub(B,A)), (sub(O,B), sub(A,B)))
D = sum(P, ())
short = [(i,j) for i in range(-3,4) for j in range(-3,4)
         if (i,j) > O and norm((i,j)) <= 3]
cross_bound = max(abs(det(r,s)) for r,s in combinations(short,2))

# If deleting seeds disconnects a generated Cayley graph with T={0}+neighbors
# (set union), let X be a remaining component and H=stab(X+T), h=|H|.
# Kneser: |(X+T)\X| >= |T+H|-h.  T+H occupies at least three H-cosets:
# its image is symmetric, contains zero, and generates the quotient; with
# at most two elements it would be the whole quotient, forcing X+T=G.
# Thus every separating set has size >= h*(max(3,ceil(|T|/h))-1).
def cut_bound(degree):
    t = degree + 1
    return min(h*(max(3, (t+h-1)//h)-1) for h in range(1,t+1))
    # h>t cannot improve the minimum, since the expression is >=2h.

def local(r):
    def eq(x,y):
        z = sub(x,y)
        assert norm(z) <= 3
        if r is None: return z == O
        k = 0 if r[0] else 1
        return det(r,z) == 0 and z[k] % r[k] == 0
    def unique(xs):
        a = []
        for x in xs:
            if not any(eq(x,y) for y in a): a.append(x)
        return a
    if any(eq(x,O) for x in D): return None
    d = len(unique(D))
    certs = []
    for i,j in combinations(range(3),2):
        seeds = unique(P[i]+P[j])
        if len(seeds) == 2: continue
        def planted(x): return any(eq(x,y) for y in seeds)
        if any(planted(add(s,A)) and planted(add(s,B)) for s in seeds):
            continue
        adj = [(h,k) for h,k in combinations(range(len(seeds)),2)
               if any(eq(add(seeds[h],v),seeds[k]) for v in D)]
        for extra in product((1,2,3), repeat=len(seeds)-2):
            c = (1,2)+extra
            if all(c[h] != c[k] for h,k in adj):
                certs.append((len(seeds),i,j,c))
                break
    best = min(certs)
    assert best[0] < cut_bound(d), (r, d, best)
    return d,best

groups = defaultdict(list)
for r in [None]+short:
    out = local(r)
    if out is None:
        groups["not three distinct points"].append(r)
    else:
        degree, (size,i,j,c) = out
        groups[(degree,size,cut_bound(degree))].append((r,i,j,c))
print("Rank-two short relations force generated order to divide a nonzero determinant <=",
      cross_bound)
print("Rank-zero/one groups: (degree, seeds used, lower bound on separating-set size)")
for k, rs in groups.items(): print(k, len(rs), rs)

def small(n,a,b):
    edges = [((t+0)%n,(t+a)%n,(t+b)%n) for t in range(n)]
    root = sorted({tuple(sorted(set(e)-{0})) for e in edges if 0 in e})
    adj = [set() for _ in range(n)]
    for e in edges:
        for x in e: adj[x].update(set(e)-{x})
    def extendible(c):
        for e in edges:
            v = [c[x] for x in e if x in c]
            if len(v)!=len(set(v)) or (len(v)==3 and v[0]^v[1]^v[2]==0):
                return False
        return True
    def verify(c):
        cols = tuple(c[x] for x in range(n))
        words = [sum((((v&u).bit_count()%2)<<x) for x,v in enumerate(cols))
                 for u in range(8)]
        for e in edges:
            m = sum(1<<x for x in e)
            assert len({w&m for w in words}) == 8
        return cols
    for p,q in combinations(root,2):
        seed_order = list(dict.fromkeys(p+q))
        seeds = set(seed_order)
        order, reached = [0], {0}
        for x in order:
            for y in sorted(adj[x]-seeds-reached):
                order.append(y)
                reached.add(y)
        if len(seeds)+len(order)!=n: continue
        for extra in product((1,2,3),repeat=len(seeds)-2):
            c = dict(zip(seed_order,(1,2)+extra))
            if not extendible(c): continue
            for x in reversed(order):
                for v in range(1,8):
                    c[x]=v
                    if extendible(c): break
                else: raise AssertionError(("greedy failure",n,a,b,x))
            return "planted",verify(c)
    def backtrack(x,c):
        if x==n: return verify(c)
        for v in range(1,8):
            c[x]=v
            if extendible(c):
                sol = backtrack(x+1,c)
                if sol is not None: return sol
        del c[x]
    sol = backtrack(0,{})
    assert sol is not None, (n,a,b)
    return "unrestricted",sol

print("Finite branch: every rooted generating pair, without affine reduction")
for n in range(3,cross_bound+1):
    counts, residual = Counter(), []
    for a,b in combinations(range(1,n),2):
        if gcd(n,a,b)!=1: continue
        method,c = small(n,a,b)
        counts[method] += 1
        if method=="unrestricted":
            residual.append((a,b,c))
    print(n, dict(counts), "residual (a,b,columns):", residual)
```
