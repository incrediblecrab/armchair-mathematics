```python
from itertools import permutations, product, combinations_with_replacement
from collections import Counter
from functools import cache
from math import gcd
from sympy import Matrix

def shapes(blocks):
    out = []
    for b in sorted(set(permutations(blocks))):
        for g in product((1, 2, 3), repeat=len(b)-1):
            out.append(tuple(sum(g[i:]) for i, size in enumerate(b) for _ in range(size)))
    return sorted(out, key=lambda x: (sum(x), x))

# Enumerate skew LR tableaux by their four letter multiplicities in each row.
# The fifth letter never occurs because mu[4] = 0.
def lr(l, m, n, keep):
    witnesses = []
    if any(max(x, y) > z for x, y, z in zip(l, m, n)):
        return 0, witnesses
    top = n[0] - l[0]
    if top > m[0]:
        return 0, witnesses
    rows = [(top, 0, 0, 0)] + [None]*4
    count = 0

    def visit(r, A, B, C, D, p0, p1, p2, p3):
        nonlocal count
        L, N = l[r], n[r]
        t = N-L
        # pk is the last column of the preceding row occupied by the
        # inner partition or a letter <= k. Column strictness gives N <= p3.
        if N > p3:
            return
        ha = min(m[0]-A, p0-L)
        hb = min(m[1]-B, A-B)
        hc = min(m[2]-C, B-C)
        hd = min(m[3]-D, C-D)
        # A-B, B-C, C-D are the ballot bounds before reading this row.
        if r == 4:
            a, b, c, d = m[0]-A, m[1]-B, m[2]-C, m[3]-D
            if (a <= ha and b <= hb and c <= hc and d <= hd
                    and L+a+b <= p1 and L+a+b+c <= p2):
                count += 1
                if len(witnesses) < keep:
                    rows[r] = (a,b,c,d)
                    witnesses.append(tuple(rows))
            return
        for a in range(max(0,t-hb-hc-hd), min(t,ha)+1):
            for b in range(max(0,t-a-hc-hd), min(t-a,hb,p1-L-a)+1):
                z = t-a-b
                for c in range(max(0,z-hd), min(z,hc,p2-L-a-b)+1):
                    d = z-c
                    if len(witnesses) < keep:
                        rows[r] = (a,b,c,d)
                    visit(r+1,A+a,B+b,C+c,D+d,L,L+a,L+a+b,L+a+b+c)

    visit(1,top,0,0,0,l[0],n[0],n[0],n[0])
    return count, witnesses

P = shapes((2,1,1,1))
Q = shapes((2,2,1))
assert (len(P),len(Q)) == (108,27)
base, survivors = Counter(), []
for l, m in combinations_with_replacement(P, 2):
    weight = 1 if l == m else 2
    for q in Q:
        shift, rem = divmod(sum(l)+sum(m)-sum(q), 5)
        if rem or shift < 0:
            continue
        n = tuple(x+shift for x in q)
        f, w = lr(l,m,n,3)
        base[f] += weight
        if f == 3:
            survivors.append((l,m,n,weight,w))
print("Size-compatible ordered triples:", sum(base.values()),
      "ordered base-three:", base[3], "up to input swap:", len(survivors), flush=True)

grid = sorted((x,y) for x in range(6) for y in range(6-x))
inside = [p for p in grid if min(p)>0 and sum(p)<5]
directions = [(1,0),(0,1),(-1,1),(-1,0)]
rhombi = []
for u,v in zip(directions,directions[1:]):
    for x,y in grid:
        p = (x,y)
        q = (x+u[0], y+u[1])
        r = (x+v[0], y+v[1])
        s = (q[0]+v[0], q[1]+v[1])
        if q in grid and r in grid and s in grid:
            rhombi.append((q,r,p,s))  # obtuse pair first
assert len(inside)==6 and len(rhombi)==30
normals = [tuple(int(h==q)+int(h==r)-int(h==p)-int(h==s) for h in inside)
           for q,r,p,s in rhombi]

def hive(l,m,n,rows):
    h = {(x,y): sum(l[:x+y]) + sum(sum(row[:y]) for row in rows[:x+y])
         for x,y in grid}
    for i in range(6):
        assert (h[i,0],h[0,i],h[5-i,i]) == (sum(l[:i]),sum(n[:i]),sum(l)+sum(m[:i]))
    sl = [h[q]+h[r]-h[p]-h[s] for q,r,p,s in rhombi]
    assert min(sl) >= 0
    return tuple(h[p] for p in inside), sum(1<<j for j,k in enumerate(sl) if k==0)

# Exact homogeneous Fourier-Motzkin feasibility: all rows are >= 0,
# except the target row, which must be > 0.
def can_increase(active, target):
    R = {a: a==target for a in active}
    d = 6
    while R:
        if R.pop((0,)*d, False):
            return False
        if not R:
            return True
        S = {}
        def add(a, strict):
            k = gcd(*a) if a else 0
            if k > 1:
                a = tuple(x//k for x in a)
            S[a] = S.get(a,False) or strict
        eq = next((a for a in R if tuple(-x for x in a) in R), None)
        if eq is not None:
            j = next(i for i,x in enumerate(eq) if x)
            if eq[j] < 0:
                eq = tuple(-x for x in eq)
            for a,strict in R.items():
                add(tuple(eq[j]*a[i]-a[j]*eq[i] for i in range(d) if i!=j), strict)
        else:
            j = min(range(d), key=lambda i: sum(a[i]>0 for a in R)*sum(a[i]<0 for a in R))
            pos = [a for a in R if a[j]>0]
            neg = [a for a in R if a[j]<0]
            for a,strict in R.items():
                if not a[j]:
                    add(a[:j]+a[j+1:], strict)
            for a in pos:
                for b in neg:
                    add(tuple(a[j]*b[i]-b[j]*a[i] for i in range(d) if i!=j), R[a] or R[b])
        R, d = S, d-1
    return True

@cache
def affine_hull(common):
    # At the barycenter of the three integer hives, precisely the common
    # tight rhombi constrain infinitesimal directions. A positive directional
    # slack is possible iff that slack has positive maximum on the real hive.
    indices = [i for i in range(30) if common>>i & 1]
    active = set(normals[i] for i in indices)
    forced = {a for a in active if not can_increase(active,a)}
    universal = sum(1<<i for i in indices if normals[i] in forced)
    return 6-(Matrix(list(forced)).rank() if forced else 0), universal

def twice(p):
    return tuple(2*x for x in p)

hist, examples = Counter(), {}
for l,m,n,weight,w in survivors:
    hs = [hive(l,m,n,row) for row in w]
    points, masks = zip(*hs)
    assert len(set(points))==3
    dim, universal = affine_hull(masks[0] & masks[1] & masks[2])
    I = sum(mask==universal for mask in masks)
    f2 = lr(twice(l),twice(m),twice(n),0)[0]
    key = (dim,I,f2)
    hist[key] += weight
    if key not in examples or (sum(n),l,m,n) < examples[key][0]:
        examples[key] = ((sum(n),l,m,n),points,[i for i in range(30) if universal>>i & 1])

print("Ordered histogram (actual dimension, interior lattice points, doubled LR):", sorted(hist.items()))
print("Interior coordinate order:", inside)
for key, ((_,l,m,n),points,tight) in sorted(examples.items()):
    L,M,N = map(twice,(l,m,n))
    f2,w2 = lr(L,M,N,100)
    print("Example",key, "lambda,mu,nu =", (l,m,n), "base hives =",points,
          "universal rhombi (0-based) =",tight, "doubled hives =",
          [hive(L,M,N,row)[0] for row in w2], "exact doubled count =",f2)
```
