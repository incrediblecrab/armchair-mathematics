```python
from itertools import product, combinations
from collections import Counter, deque
from fractions import Fraction as Q
import numpy as np

# Each edge is replaced by a path of length 1, 2, or 3. The length-3
# option matters: it can suppress a forbidden 5-cycle without forcing
# the endpoints to overlap. Ports themselves remain intact squares.
pals = [sum(1 << c for c in p) for p in combinations(range(5), 2)]
words = np.array(list(product(pals, repeat=4)), dtype=np.uint8)
def orbit(q):
    return tuple(sorted(sum(((int(x)>>c)&1)<<i for i,x in enumerate(q))
                        for c in range(5)))
keys = [orbit(q) for q in words]
oid = {k:i for i,k in enumerate(dict.fromkeys(keys))}
ids = np.array([oid[k] for k in keys])
repidx = np.unique(ids, return_index=True)[1]
rep = words[repidx]
K = len(rep)
lens = list(product((1,2,3), repeat=4))
U = (1,1,1,1)
sq = [i for i,q in enumerate(rep) if not any(q & np.roll(q,-1))]
sq.sort(key=lambda i:(rep[i][1]!=rep[i][3], rep[i][0]!=rep[i][2]))
assert len(sq)==3
# Boolean powers of the Petersen adjacency matrix, checked independently.
D = np.array([[not a&b for b in pals] for a in pals],dtype=int)
for d in range(1,5):
    power = np.linalg.matrix_power(D,d)>0
    assert all(power[i,j] == (not a&b if d==1 else bool(a&b) if d==2
                              else a!=b if d==3 else True)
               for i,a in enumerate(pals) for j,b in enumerate(pals))

def pack(mask):
    return int.from_bytes(np.packbits(mask,bitorder="little").tobytes(),"little")
def allowed(x,y,d):
    return (x&y)==0 if d==1 else (x&y)!=0 if d==2 else x!=y
ring = {r:pack(np.logical_and.reduce(
    [allowed(rep[:,i],rep[:,(i+1)%4],r[i]) for i in range(4)])) for r in lens}
# Reachable orbits at the other end of four radial paths, from each of A,B,C.
reach = {}
for v in lens:
    out = []
    for h in sq:
        keep = np.logical_and.reduce([allowed(rep[h,i],words[:,i],v[i])
                                      for i in range(4)])
        out.append(sum(1<<int(i) for i in np.unique(ids[keep])))
    reach[v]=out
def ok(v,r):
    # The other ring of this band is intact. Short odd cycles can only
    # come from base 4-cycles with replacement lengths summing to five.
    return all(1+r[i]+v[i]+v[(i+1)%4]!=5 for i in range(4))
def rel(rows):
    return sum(int(bool(x))<<i for i,x in enumerate(rows))
def compose(g,h):
    return rel(any((g>>(3*i+j))&(h>>(3*j+k))&1 for j in range(3))
               for i in range(3) for k in range(3))
def edges(g):
    return tuple(tuple(j for j in range(3) if g>>(3*i+j)&1) for i in range(3))
def rot(g):
    return rel((g>>(3*i+(0,2,1)[j]))&1 for i in range(3) for j in range(3))
counts, example = Counter(), {}
for v in lens:
    if ok(v,U):
        g = rel(reach[v][i] & (1<<sq[j]) for i in range(3) for j in range(3))
        counts[1,g]+=1
        example.setdefault(g,(v,))
for r in lens:
    if sum(r)==5:
        continue
    choices=[v for v in lens if ok(v,r)]
    for v in choices:
        S=[x & ring[r] for x in reach[v]]
        for w in choices:
            g=rel(S[i]&reach[w][j] for i in range(3) for j in range(3))
            counts[2,g]+=1
            example.setdefault(g,(v,r,w))
print("A=alternating, B=split 0/2, C=split 1/3; indices 0,1,2")
for d in (1,2):
    print("bands, labeled blocks, distinct relations, no A->A:",
          d,sum(n for (i,g),n in counts.items() if i==d),
          sum(i==d for i,g in counts),
          sum(n for (i,g),n in counts.items() if i==d and not g&1))
gens={g:(example[g],0) for g in example}
for g,w in example.items():
    gens.setdefault(rot(g),(w,1))
I=273
assert edges(I)==((0,),(1,),(2,))
seen={I:()}
queue=deque([I])
while queue:
    g=queue.popleft()
    for h in gens:
        f=compose(g,h)
        if f not in seen:
            seen[f]=seen[g]+(h,)
            queue.append(f)
minimal=[g for g in seen if not any(h!=g and (h&g)==h for h in seen)]
print("semigroup incl. identity, inclusion-minimal relations:",len(seen),len(minimal))
for g in sorted(minimal):
    print("minimal rows; shortest attaining blocks (path-length tuples, quarter-turn):",
          edges(g),[gens[h] for h in seen[g]])
def cyclic(g):
    return any(any((p>>(3*i+i))&1 for i in range(3))
               for p in (g,compose(g,g),compose(compose(g,g),g)))
print("acyclic relations (5:2 search only):",[edges(g) for g in seen if not cyclic(g)])

# Exact common stationary laws of this finite-state subrelation.
# Hall inequalities characterize a joint law with both marginals x:
# x(S) <= x(N(S)). Coordinates below are masses on A,B,C (sum 1).
ineq={(1,0,0),(0,1,0),(0,0,1)}
for g in minimal:
    rows=edges(g)
    for s in range(1,8):
        ns={j for i in range(3) if s>>i&1 for j in rows[i]}
        ineq.add(tuple(int(i in ns)-((s>>i)&1) for i in range(3)))
vertices=set()
for a,b in combinations(ineq,2):
    z=tuple(a[(j+1)%3]*b[(j+2)%3]-a[(j+2)%3]*b[(j+1)%3] for j in range(3))
    if not sum(z):
        continue
    x=tuple(Q(t,sum(z)) for t in z)
    if all(sum(t*u for t,u in zip(x,h))>=0 for h in ineq):
        vertices.add(x)
print("exact vertices of common stationary mixture polytope:",sorted(vertices))
for x in sorted(vertices):
    laws=((1,0,0,0,0,2,2),(0,1,0,1,0,1,2),(0,0,1,0,1,2,1))
    print("seven-mask law [empty,0,1,2,3,02,13]:",
          tuple(str(sum(x[i]*laws[i][j] for i in range(3))/5) for j in range(7)))
```
