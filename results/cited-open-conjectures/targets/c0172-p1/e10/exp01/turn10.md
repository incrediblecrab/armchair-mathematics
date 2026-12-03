```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from time import monotonic
import networkx as nx
from pysat.solvers import Glucose3

# Generalize the 11-vertex blocked pair. Take k>=3 cyclic poles. Between
# consecutive poles put a path of w>=1 tips, all adjacent to both poles;
# do not join the poles directly. The pair11 widths are (2,2,2,1).
# For w>=2 adding the pole-pole edge to an individual cell triangulates
# the sphere, so the two exposed tips are determined up to reversal.
# The ring has two large faces. At least one must be filled. On that rim
# a locked pole and its adjacent rim tip cannot both stay locked: the
# triangle at their edge would have to add a neighbor to one of them.
# Test this NECESSARY condition, without assuming that it is sufficient.

def cap(m):
    return 15 if m.bit_count() >= 3 else m

def numbered(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b

@cache
def tip_masks(w, inner_lock, p, q):
    out = set()
    for c in product(range(4), repeat=w):
        for j in range(w):
            if j == 0 and not inner_lock:
                continue
            seen = {p,q}
            if j:
                seen.add(c[j-1])
            if j+1 < w:
                seen.add(c[j+1])
            if len(seen) < min(3,2+(j>0)+(j+1<w)):
                break
        else:
            out.add(cap(sum(1<<v for v in set(c))))
    return tuple(sorted(s for s in out if not any(s!=t and s&t==s for t in out)))

# A width >=3 has the same useful interface as width 3 for every length:
# for p!=q let A,B be the other colors, and assign tips p,A,B,A,B,...
# This satisfies even all tip stars and shows three colors to both poles.
# For p==q the locked outer tip cannot see three colors.
for w,il,p,q in product(range(3,7),(False,True),range(4),range(4)):
    assert tip_masks(w,il,p,q) == ((15,) if p!=q else ())
print("cell mask interfaces independently enumerated for widths 3..6",flush=True)

# The incoming mask is the colors supplied by the preceding cell to its
# two poles. More colors can only help, so keep its realizable maxima.
# Up to color permutation fixing the first pole at 0, these are all
# possible incoming boundary types (depending on the preceding width).
incoming = {1:(1,2), 2:(3,6), 3:(15,)}
for w,il,p,q in product((1,2),(False,True),range(4),range(4)):
    assert all(m.bit_count()==w for m in tip_masks(w,il,p,q))

def initial(w):
    return tuple(1<<m for m in incoming[w])

@cache
def step_one(pos,prev,w,left,right):
    p,m = divmod(pos,16)
    need = min(3,prev+w) if left else 0
    # Maximal low-star set consistent with the chosen locked poles and
    # the designated fillable side: lock all other tips, and lock the
    # inner tip too exactly when neither adjacent pole is locked.
    inner_lock = not (left or right)
    z = 0
    for q in range(4):
        for s in tip_masks(w,inner_lock,p,q):
            if (m|s).bit_count() >= need:
                z |= 1 << (16*q+s)
    return z

@cache
def step_row(row,prev,w,left,right):
    z = 0
    for i in numbered(row):
        z |= step_one(i,prev,w,left,right)
    return z

def advance(R,prev,w,left,right):
    return tuple(step_row(row,prev,w,left,right) for row in R)

def trace(R,w):
    return any(row & (1<<m) for row,m in zip(R,incoming[w]))

def build(widths,locks):
    n = len(widths)
    G = nx.cycle_graph(n)
    G.remove_edges_from(list(G.edges()))
    required = {i for i in range(n) if locks[i]}
    faces,left_rim,right_rim = [],[],[]
    for i,w in enumerate(widths):
        j = (i+1)%n
        t = list(range(len(G),len(G)+w))
        left_rim.extend((i,t[0]))
        right_rim.extend((i,t[-1]))
        for z in t:
            G.add_edges_from(((i,z),(j,z)))
        for a,b in zip(t,t[1:]):
            G.add_edge(a,b)
            faces.extend(((i,a,b),(j,b,a)))
        required.update(t[1:])
        if not (locks[i] or locks[j]):
            required.add(t[0])
    faces += [tuple(reversed(left_rim)),tuple(right_rim)]
    darts = Counter((f[k-1],v) for f in faces for k,v in enumerate(f))
    assert all(a!=b and c==darts[b,a]==1 for (a,b),c in darts.items())
    assert len(G)-G.number_of_edges()+len(faces)==2
    return G,sorted(required),faces

def direct(widths,locks):
    G,S,F = build(widths,locks)
    var = lambda v,c: 1+4*v+c
    flag = lambda v: 4*len(G)+1+v
    with Glucose3() as sat:
        for v in G:
            sat.add_clause([var(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):
                sat.add_clause([-var(v,a),-var(v,b)])
            for C in combinations(range(4),min(3,G.degree(v))-1):
                sat.add_clause([-flag(v),*[var(w,c) for w in G[v] for c in range(4) if c not in C]])
        solve = lambda U:sat.solve(assumptions=[flag(v) for v in U])
        if solve(S):
            c = {v:next(q for q in range(4) if var(v,q) in sat.get_model()) for v in G}
            assert all(len({c[w] for w in G[v]})>=min(3,G.degree(v)) for v in S)
            return True
        essential = S[:]
        for v in S:
            if not solve([x for x in essential if x!=v]):
                essential.remove(v)
        print("blocked rim-compatible core (not yet a filling)",widths,locks,
              "faces",F,"essential stars",[(v,G.degree(v)) for v in essential],flush=True)
        return False

def transfer(widths,locks):
    kinds = tuple(min(3,w) for w in widths)
    R = initial(kinds[-1])
    for i,w in enumerate(kinds):
        R = advance(R,kinds[i-1],w,locks[i],locks[(i+1)%len(kinds)])
    return trace(R,kinds[-1])

checks = 0
for widths in list(product(range(1,4),repeat=3))+[(2,2,2,1),(4,1,3,5),(2,6,2,1)]:
    for locks in product((False,True),repeat=len(widths)):
        assert direct(widths,locks)==transfer(widths,locks)
        checks += 1
print("independent neighborhood-SAT vs cyclic transfer checks",checks,flush=True)

def subset(A,B):
    return all(a&b==a for a,b in zip(A,B))

def close():
    # Keep inclusion-minimal reachable relations with identical boundary
    # metadata. A rejected trace remains rejected on any smaller relation.
    D = defaultdict(dict)
    for prev,left in product(range(1,4),(False,True)):
        D[prev,left,prev,left,0][initial(prev)] = ()
    count = rounds = 0
    while True:
        rounds += 1
        changed = False
        snapshot = [(key,R,word) for key,V in D.items() for R,word in V.items()]
        for (start,first,prev,left,length),R,word in snapshot:
            for w,right in product(range(1,4),(False,True)):
                H = advance(R,prev,w,left,right)
                count += 1
                n = min(3,length+1)
                if n==3 and w==start and right==first and not trace(H,start):
                    path = word+((w,left),)
                    widths,locks = zip(*path)
                    assert not direct(widths,locks)
                    return
                V = D[start,first,w,right,n]
                if any(subset(Q,H) for Q in V):
                    continue
                for Q in tuple(V):
                    if subset(H,Q):
                        del V[Q]
                V[H] = word+((w,left),)
                changed = True
        if not changed:
            break

    # Check the final induction certificate, not just the termination flag.
    steps = closed = 0
    for (start,first,prev,left,n),V in D.items():
        for R in V:
            if n==3 and start==prev and first==left:
                assert trace(R,start)
                closed += 1
            for w,right in product(range(1,4),(False,True)):
                H = advance(R,prev,w,left,right)
                assert any(subset(Q,H) for Q in D[start,first,w,right,min(3,n+1)])
                steps += 1
    assert all(any(subset(Q,initial(w)) for Q in D[w,x,w,x,0])
               for w,x in product(range(1,4),(False,True)))
    print("fixed point rounds",rounds,"search transitions",count,
          "retained relations",sum(map(len,D.values())),"closed traces",closed,
          "certificate successor inclusions",steps,
          "by clipped length",{i:sum(len(V) for k,V in D.items() if k[-1]==i) for i in range(4)},
          flush=True)
    print("No fill-preserving coupled obstruction on any such pole ring,",
          "for arbitrary ring length, arbitrary positive cell widths,",
          "and even without limiting how many degree-four/five stars are selected.",flush=True)

start = monotonic()
close()
print("elapsed",round(monotonic()-start,2),flush=True)
```
