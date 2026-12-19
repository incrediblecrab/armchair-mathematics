```python
from collections import Counter
from functools import cache
from itertools import combinations
from time import monotonic
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

start = monotonic()
N, n = 11, 8
T = ((0,2),(2,4),(4,6),(6,8),(0,8),(8,10),(0,4),(0,6))
E = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
Z = (0,)*n
def arc(a,b): return min(a,b), max(a,b)
def cross(u,v):
    a,b = u; c,d = v
    return a<c<b<d or c<a<d<b
def mul(A,B):
    C = Counter()
    for u,c in A.items():
        for v,d in B.items():
            C[tuple(x+y for x,y in zip(u,v))] += c*d
    return C
@cache
def P(t):
    a,b = t
    if b-a in (1,N-1): return Counter({Z:1})
    if t in T: return Counter({E[T.index(t)]:1})
    k = next(i for i,s in enumerate(T) if cross(t,s)); c,d = T[k]
    R = mul(P(arc(a,c)),P(arc(b,d))) + mul(P(arc(a,d)),P(arc(b,c)))
    return {tuple(x-y for x,y in zip(u,E[k])):h for u,h in R.items()}
arcs = [t for t in combinations(range(N),2) if t[1]-t[0] not in (1,N-1)]
U = [arcs.index(arc((a+1)%N,(b+1)%N)) for a,b in T]

B = Matrix.zeros(n)
edges = set(T) | {(i,i+1) for i in range(N-1)} | {(0,N-1)}
for a,b,c in combinations(range(N),3):
    sides = [(a,b),(b,c),(a,c)]
    if not set(sides)<=edges: continue
    for s,t in zip(sides,sides[1:]+sides[:1]):
        if s in T and t in T:
            i,j = T.index(s),T.index(t)
            B[i,j] += 1; B[j,i] -= 1
assert abs(B.det()) == 1
Bi = B.inv()
S = [list(P(t)) for t in arcs]
H = []
for support in S:
    hs = [tuple(map(int,Bi*Matrix(u))) for u in support]
    lo = tuple(map(min,zip(*hs)))
    bits = []
    for h in hs:
        x = tuple(a-b for a,b in zip(h,lo))
        assert set(x) <= {0,1}
        bits.append(sum(v<<i for i,v in enumerate(x)))
    H.append(bits)

# Each split is a unit tree edge between two polygon boundary gaps.
# Subtract endpoint potentials so every boundary Plucker weight is zero.
def ray(s):
    a,b = s
    e = [int(i==a or i==b) for i in range(N)]
    h = [sum((-1)**i*v for i,v in enumerate(e))]
    for i in range(N-1): h.append(2*e[i]-h[-1])
    assert h[-1]+h[0]==2*e[-1]
    return tuple(2*((a<i<=b) != (a<j<=b))-h[i]-h[j] for i,j in T)
rays = list(map(ray,arcs))
assert all(any(r) for r in rays)
width = max(map(len,S))
mask = (1<<width)-1
full = sum(((1<<len(s))-1)<<(k*width) for k,s in enumerate(S))
def face(w):
    result = 0
    for k,s in enumerate(S):
        scores = [sum(x*y for x,y in zip(w,u)) for u in s]
        m = max(scores)
        result |= sum(1<<i for i,z in enumerate(scores) if z==m)<<(k*width)
    return result
rayfaces = list(map(face,rays))

# Get exact lattice generators: varying binary coordinates with identical
# columns across the face form a block. Verify each block is itself an
# actual difference of two face points, not merely in their rational span.
@cache
def blocks(k,f):
    hs = [v for i,v in enumerate(H[k]) if f>>i&1]
    assert hs
    D = {}
    for j in range(n):
        col = tuple(v>>j&1 for v in hs)
        if min(col)!=max(col):
            D[col] = D.get(col,0) | 1<<j
    V = set(hs)
    for b in D.values():
        assert any(not (v&b) and (v|b) in V for v in V), (arcs[k],f,b)
    return sum(1<<b for b in D.values())

@cache
def smith(key):
    bs = [i for i in range(1,key.bit_length()) if key>>i&1]
    if not bs: return True, (), 0
    A = Matrix(n,len(bs),lambda i,j:bs[j]>>i&1)
    D = smith_normal_form(A,domain=ZZ)
    inv = tuple(abs(int(D[i,i])) for i in range(min(D.shape)) if D[i,i])
    return len(inv)==len(bs) and all(x==1 for x in inv), inv, len(bs)

compat = [sum(1<<j for j in range(i+1,len(arcs)) if not cross(s,arcs[j]))
          for i,s in enumerate(arcs)]
census = Counter()
stats = [Counter(),Counter()]
first = [None,None]
rotset = set(U)
def visit(cand,f,chosen):
    census[len(chosen)] += 1
    allkey = rotkey = 0
    rem = f
    for k in range(len(arcs)):
        b = blocks(k,rem&mask); rem >>= width
        allkey |= b
        if k in rotset: rotkey |= b
    for i,key in enumerate((rotkey,allkey)):
        ok,inv,m = smith(key)
        stats[i][("primitive independent" if ok else
                  "dependent only" if all(v==1 for v in inv) else "torsion")] += 1
        if not ok and first[i] is None:
            first[i] = ([arcs[j] for j in chosen], inv, m,
                        [b for b in range(1,key.bit_length()) if key>>b&1])
    while cand:
        h = cand & -cand; cand ^= h; j = h.bit_length()-1
        visit(cand&compat[j], f&rayfaces[j], chosen+(j,))
visit((1<<len(arcs))-1,full,())
print("det(B)", B.det(), "split-cone counts by dimension",sorted(census.items()))
for label,st,ex in zip(("one-vertex rotation","all 44 diagonals together"),stats,first):
    print(label,dict(st),"first non-primitive-independent union",ex)
print("distinct union matrices",smith.cache_info().currsize,
      "distinct single-factor faces",blocks.cache_info().currsize,
      "seconds",round(monotonic()-start,2))
```
