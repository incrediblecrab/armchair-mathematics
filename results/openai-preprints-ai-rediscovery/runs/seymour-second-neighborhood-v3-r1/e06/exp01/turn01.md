```python
from itertools import combinations, permutations, product
from functools import lru_cache
from fractions import Fraction
from collections import Counter
from math import gcd

def relabel(g, p):
    return tuple(sum(1 << j for j in range(len(p)) if g[i] >> p[j] & 1) for i in p)

def extend(reps):
    n = len(reps[0])
    perms = list(permutations(range(n + 1)))
    seen, out = set(), []
    for g in reps:
        for t in product(range(3), repeat=n):
            h = tuple(g[i] | ((t[i] == 1) << n) for i in range(n)) + (
                sum(1 << i for i in range(n) if t[i] == 2),)
            if h not in seen:
                out.append(h)
                seen.update(relabel(h, p) for p in perms)
    return out

@lru_cache(None)
def matrix(g, S):
    return tuple(tuple(int(bool(g[i] >> j & 1)) -
                       int(i != j and not (g[i] >> j & 1) and
                           any((g[i] >> k & 1) and (g[k] >> j & 1) for k in S))
                       for j in S) for i in S)

def strong(g):
    for i in range(len(g)):
        s = 1 << i
        while True:
            t = s
            for j in range(len(g)):
                if s >> j & 1:
                    t |= g[j]
            if t == s:
                break
            s = t
        if s != (1 << len(g)) - 1:
            return False
    return True

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def det(A):
    if not A:
        return 1
    return sum((-1)**j * a * det(tuple(r[:j]+r[j+1:] for r in A[1:]))
               for j, a in enumerate(A[0]) if a)

@lru_cache(None)
def duals(M):
    # Enumerate primitive extreme rays of y>=0, y^T M<=0.
    n = len(M)
    out = set()
    for k in range(1, n+1):
        for I in combinations(range(n), k):
            for J in combinations(range(n), k-1):
                A = tuple(tuple(M[i][j] for i in I) for j in J)
                a = tuple((-1)**l * det(tuple(r[:l]+r[l+1:] for r in A))
                          for l in range(k))
                if all(t < 0 for t in a):
                    a = tuple(-t for t in a)
                if min(a) <= 0:
                    continue
                h = gcd(*a)
                y = [0]*n
                for i,t in zip(I,a):
                    y[i] = t//h
                if all(dot(y,c) <= 0 for c in zip(*M)):
                    out.add(tuple(y))
    return sorted(out)

@lru_cache(None)
def separator(M, v):
    # Vertex of x>=0, (Mx)_i>=1 (i!=v), via Cramer's rule.
    n = len(M)
    rows = [i for i in range(n) if i != v]
    for k in range(1, len(rows)+1):
        for I in combinations(range(n), k):
            for J in combinations(rows,k):
                A = tuple(tuple(M[j][i] for i in I) for j in J)
                d = det(A)
                if not d:
                    continue
                x = [0]*n
                for l,i in enumerate(I):
                    x[i] = (1 if d > 0 else -1)*det(tuple(
                        r[:l]+(1,)+r[l+1:] for r in A))
                if min(x) >= 0 and all(dot(M[j],x) >= abs(d) for j in rows):
                    h = gcd(*x)
                    return tuple(t//h for t in x)
    raise AssertionError(("no separator", M,v))

def lift(n,S,y):
    a = [0]*n
    for i,t in zip(S,y):
        a[i] = t
    return tuple(a)

def head_rows(g,S,d,v):
    V = tuple(range(len(g)))
    M = matrix(g,V)
    out = []
    for a in duals(matrix(g,S)):
        y = lift(len(g),S,a)
        r = tuple(dot(y,c) for c in zip(*M))
        assert all(r[j] <= 0 for j in V if j not in (d,v))
        out.append((r[d],r[v],y))
    return out

def glue(rows):
    # In two head coordinates a single ray or a crossing pair suffices.
    # Otherwise return a positive integer price vector strict on every ray.
    for a,b,y in rows:
        if max(a,b) <= 0:
            return ("glue", [(1,y)])
    lo,hi = Fraction(0),None
    lower,upper = None,None
    for a,b,y in rows:
        if a > 0 and Fraction(-b,a) > lo:
            lo,lower = Fraction(-b,a),(a,b,y)
        if a < 0 and (hi is None or Fraction(b,-a) < hi):
            hi,upper = Fraction(b,-a),(a,b,y)
    if hi is not None and hi <= lo:
        a,b,y = lower
        c,e,z = upper
        assert -c*b+a*e <= 0
        return ("glue",[(-c,y),(a,z)])
    t = lo+1 if hi is None else (lo+hi)/2
    assert t > 0 and all(a*t+b > 0 for a,b,_ in rows)
    return ("separated",(t.numerator,t.denominator))

def losses(g,S,h):
    T = tuple(j for j in S if j != h)
    A,B = matrix(g,S),matrix(g,T)
    return [(i,j) for u,i in enumerate(T) for w,j in enumerate(T)
            if B[u][w] > A[S.index(i)][S.index(j)]]

reps = [()]
examples = {}
for n in range(1,6):
    reps = extend(reps)
    if n < 3:
        continue
    V = tuple(range(n))
    count = Counter()
    for g in reps:
        if not strong(g):
            continue
        count["strong"] += 1
        D = [tuple(j for j in V if j != d) for d in V]
        forced = {}
        for d in V:
            N = matrix(g,D[d])
            ys = duals(N)
            assert ys
            for k,v in enumerate(D[d]):
                avoid = next((y for y in ys if y[k] == 0),None)
                if avoid is None:
                    x = separator(N,k)
                    assert x[k] > 0
                    forced[d,v] = x
                    count["ordered_forced"] += 1
                else:
                    count["ordered_avoidable"] += 1
        for d,v in combinations(V,2):
            if (d,v) not in forced or (v,d) not in forced:
                continue
            count["mutual"] += 1
            U = tuple(i for i in V if i not in (d,v))
            A,B = head_rows(g,D[d],d,v),head_rows(g,D[v],d,v)
            C = head_rows(g,U,d,v)
            assert C
            assert all(b <= 0 for a,b,y in A) and all(a <= 0 for a,b,y in B)
            two,three = glue(A+B),glue(A+B+C)
            kind = ("one deletion ray" if any(max(a,b)<=0 for a,b,y in A+B)
                    else "two deletion rays" if two[0]=="glue"
                    else "double deletion helps" if three[0]=="glue"
                    else "even double deletion insufficient")
            count[kind] += 1
            if kind not in examples:
                examples[kind] = dict(
                    out=[[j for j in V if g[i] >> j & 1] for i in V],
                    heads=(d,v), separator_G_minus_d=forced[d,v],
                    separator_G_minus_v=forced[v,d], private_losses={
                        "G to G-d":losses(g,V,d), "G-d to U":losses(g,D[d],v),
                        "G to G-v":losses(g,V,v), "G-v to U":losses(g,D[v],d)},
                    rays_G_minus_d=A,rays_G_minus_v=B,rays_U=C,
                    two=two,three=three)
    print(n,dict(count))
for k,s in examples.items():
    print(k,s)
```
