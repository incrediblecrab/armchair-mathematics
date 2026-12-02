```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, prod

@cache
def F(p,q):
    return sum((-1)**j * comb(3,j) * comb(p-j+3,3) * comb(q-j+3,3)
               for j in range(min(3,p,q)+1))

masks = (1,2,4,8,3,5,9,14,15)
vertices = [tuple((i & m).bit_count()%2 for m in masks) for i in range(16)]
sums = {(0,)*9}
for k in range(5):
    actual = Counter()
    for v in sums:
        d,r = divmod(v[0]+v[1]-v[4],2)
        assert not r
        b,c = v[1]-d,v[0]-d
        actual[k-b-c-d,b,c,d] += 1
    expected = {(k-b-c-d,b,c,d):F(k-b-c-d,b)*F(c,d)
                for b in range(k+1) for c in range(k-b+1) for d in range(k-b-c+1)}
    assert actual == expected
    if k < 4:
        sums = {tuple(x+y for x,y in zip(v,w)) for v in sums for w in vertices}
print("Conditional code fibers agree with distinct bit-vector sums for k=0..4.", flush=True)

# An oriented edge carries an unordered forest. Each child vertex z on
# edge xy carries the two ordered forests on xz and zy.
@cache
def add_one(T):
    out = {tuple(sorted(T+(((),()),)))}
    for i,(l,r) in enumerate(T):
        rest = T[:i]+T[i+1:]
        out.update(tuple(sorted(rest+((u,r),))) for u in add_one(l))
        out.update(tuple(sorted(rest+((l,u),))) for u in add_one(r))
    return frozenset(out)

@cache
def reverse(T):
    return tuple(sorted((reverse(r),reverse(l)) for l,r in T))

def canonical(A,B,C):
    # Interchanging root vertices 1 and 2 preserves F(a,b)F(c,d).
    return min((A,B,C),(B,A,reverse(C)))

def presentation(edges):
    children = {}
    for z,edge in enumerate(edges,3):
        children.setdefault(tuple(sorted(edge)),[]).append(z)
    def forest(x,y):
        return tuple(sorted((forest(x,z),forest(z,y))
                            for z in children.get(tuple(sorted((x,y))),())))
    return canonical(forest(0,1),forest(0,2),forest(1,2))

N = 12
E = [{()}]
for i in range(N-5):
    E.append({u for T in E[-1] for u in add_one(T)})
cases = {3:[((),(),())]}
for n in range(6,N+1):
    cases[n] = sorted({canonical(A,B,C)
                       for i in range(1,n-4) for j in range(1,n-3-i)
                       for A,B,C in product(E[i],E[j],E[n-3-i-j])})
print("Rooted branching presentations modulo the code-preserving root swap:",
      {n:len(cs) for n,cs in cases.items()}, flush=True)

def coefficient_vectors(L,n):
    s,D = n+3,n+7
    h = [sum((-1)**j*comb(D,j)*L[k-j] for j in range(k+1))
         for k in range(D+1)]
    assert h[s+1:] == [0]*(D-s) and h[:s+1] == h[:s+1][::-1]
    g = []
    for i in range(s//2+1):
        g.append(h[i]-sum(v*comb(s-2*j,i-j) for j,v in enumerate(g)))
    return h[:s+1],tuple(g)

counts = {n:[[] for _ in cs] for n,cs in cases.items()}
for k in range(N+8):
    states = [(b,c,d,F(k-b-c-d,b)*F(c,d))
              for b in range(k+1) for c in range(k-b+1) for d in range(k-b-c+1)]
    @cache
    def table(T):
        if not T:
            return [[1]*(k+1-x) for x in range(k+1)]
        pairs = [(table(l),table(r)) for l,r in T]
        return [[prod(sum(l[x][z]*r[z][y] for z in range(k-x-y+1))
                      for l,r in pairs) for y in range(k-x+1)] for x in range(k+1)]
    for n,cs in cases.items():
        if k > n+7:
            continue
        for seq,(A,B,C) in zip(counts[n],cs):
            X,Y,Z = table(A),table(B),table(C)
            seq.append(sum(w*X[b][c]*Y[b][d]*Z[c][d] for b,c,d,w in states))
    table.cache_clear()

seed = ((0,1),(0,2),(1,2))
examples = {3:presentation(()),6:presentation(seed),
            9:presentation(seed+((0,3),(2,4),(4,7)))}
tested = zeros = negatives = 0
for n,cs in cases.items():
    profiles = set()
    for T,L in zip(cs,counts[n]):
        h,g = coefficient_vectors(L,n)
        profiles.add(g)
        if n>3:
            tested += len(g)-1
            zeros += g[1:].count(0)
            negatives += sum(x<0 for x in g)
        if T == examples.get(n) or min(g)<0:
            print("example n",n,"forests",T,"L through middle",L[:(n+3)//2+1],
                  "h*",h,"gamma",g, flush=True)
    print("n",n,"distinct gamma profiles",len(profiles),
          "coordinatewise minima",tuple(map(min,zip(*profiles))), flush=True)
print("Branching nonconstant coefficients tested",tested,"zeros",zeros,"negative",negatives)
```
