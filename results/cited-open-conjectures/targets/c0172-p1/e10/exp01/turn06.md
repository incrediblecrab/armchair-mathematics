```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from time import monotonic
import networkx as nx
from pysat.solvers import Minisat22, Glucose3

# Search fillable cores directly at unbounded order: triangulate a polygon
# by an arbitrary binary tree of triangles, optionally putting a degree-3
# star in each triangle. A partial core is represented at its exposed edge.
# First try the stronger pruning certificate of one map satisfying all stars.
# If that fails, run the exact <=3-marked-target version of the same search.

def indices(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s -= b

def levels(b):
    return [1 << b] + [(1 << b) | (1 << q) for q in range(4) if q != b] + [15]

def cap(m):
    return 15 if m.bit_count() >= 3 else m

@cache
def entry(a, b, m, n):
    order = [a] + ([] if a == b else [b])
    order += [q for q in range(4) if q not in order]
    def relabel(mask):
        return sum(1 << i for i,c in enumerate(order) if mask & (1 << c))
    d = int(a != b)
    return 25*d + 5*levels(d).index(relabel(m)) + levels(0).index(relabel(n))

@cache
def down(a, b, m, n):
    return sum(1 << entry(a,b,p,q) for p in levels(b) for q in levels(a)
               if (p & m) == p and (q & n) == q)

SAME = (1 << 25)-1
DIFF = SAME << 25
LEAF = (1 << entry(0,0,1,1)) | (1 << entry(0,1,2,1))
rules = {k:[[0]*50 for _ in range(50)] for k in (0,2,3)}
for y in (0,1):
    for z in range(4):
        for mx,mzl,mzr,my in product(levels(z),levels(0),levels(y),levels(z)):
            i, j = entry(0,z,mx,mzl), entry(z,y,mzr,my)
            val = down(0,y,cap(mx | (1<<y)),cap(my | 1))
            for k in rules:
                if (mzl | mzr).bit_count() >= k:
                    rules[k][i][j] |= val

@cache
def join(A,B,k):
    if k == -1:
        # Guard needs a rainbow triangle. Giving it the fourth color then
        # satisfies every triangle corner, including both exposed terminals.
        return DIFF if A & DIFF and B & DIFF else 0
    z = 0
    for i in indices(A):
        row = rules[k][i]
        for j in indices(B):
            z |= row[j]
    return z

@cache
def can_finish(A,k,l):
    for y in (0,1):
        for m,n in product(levels(y),levels(0)):
            if (m.bit_count() >= k and n.bit_count() >= l and
                    A & (1 << entry(0,y,m,n))):
                return True
    return False

# None is a root edge; nodes are (guard, mark_at_middle, left, right).
def reconstruct(tree):
    @cache
    def size(t):
        return 0 if t is None else 1 + size(t[2]) + size(t[3])
    outer = tuple(range(size(tree)+2))
    F, T = [], []
    fresh = len(outer)
    def rec(t,x,y):
        nonlocal fresh
        if t is None:
            return
        guard, mark, left, right = t
        z = x + 1 + size(left)
        if mark:
            T.append(z)
        if guard:
            w = fresh
            fresh += 1
            F.extend(((x,y,w),(y,z,w),(z,x,w)))
        else:
            F.append((x,y,z))
        rec(left,x,z)
        rec(right,z,y)
    rec(tree,0,outer[-1])
    faces = [outer,*F]
    G = nx.Graph()
    darts = Counter((f[i-1],v) for f in faces for i,v in enumerate(f))
    G.add_edges_from(darts)
    assert all(x != y and c == darts[y,x] == 1 for (x,y),c in darts.items())
    assert nx.is_connected(G) and len(G)-G.number_of_edges()+len(faces)==2
    for v in G:
        turn = {f[i-1]:f[(i+1)%len(f)] for f in faces for i,x in enumerate(f) if x==v}
        x = next(iter(G[v]))
        seen = set()
        while x not in seen:
            seen.add(x)
            x = turn[x]
        assert seen == set(G[v])
    return G,faces,T

def independent_check(tree, endmarks, targeted):
    G,F,T = reconstruct(tree)
    T.extend(F[0][i] for i in endmarks)
    L = [v for v in G if G.degree(v) in (2,3)]
    def test(stars, cls):
        var = lambda v,c: 1+4*v+c
        with cls() as sat:
            for v in G:
                sat.add_clause([var(v,c) for c in range(4)])
                for a,b in combinations(range(4),2):
                    sat.add_clause([-var(v,a),-var(v,b)])
            for v in stars:
                for C in combinations(range(4),min(3,G.degree(v))-1):
                    sat.add_clause([var(w,c) for w in G[v] for c in range(4) if c not in C])
            return sat.solve()
    assert not test(G,Glucose3)
    print("unrestricted final graph valid maps",0,"faces_outer_first",F,flush=True)
    if targeted:
        assert len(T)<=3 and all(G.degree(v) in (4,5) for v in T)
        assert not test(L+T,Minisat22)
        L,T = list(L),list(T)
        for group in (T,L):
            for v in group[:]:
                if not test([x for x in L+T if x!=v],Minisat22):
                    group.remove(v)
        print("inclusion_minimal_blocked_targets",T,"necessary_low_stars",L,flush=True)

def direct_table(tree):
    G,F,_ = reconstruct(tree)
    a,b = F[0][0],F[0][-1]
    result = 0
    for c in product(range(4),repeat=len(G)):
        if c[a] != 0 or c[b] > 1:
            continue
        masks = {v:sum(1<<q for q in {c[w] for w in G[v]}) for v in G}
        if all(masks[v].bit_count() >= min(3,G.degree(v)) for v in G if v not in (a,b)):
            result |= down(0,c[b],cap(masks[a]),cap(masks[b]))
    return result

def crosscheck():
    sub = [(None,LEAF)]
    for g in (False,True):
        sub.append(((g,False,None,None),join(LEAF,LEAF,-1 if g else 2)))
    count = 0
    for (l,A),(r,B),g in product(sub,sub,(False,True)):
        tree = (g,False,l,r)
        calc = join(A,B,-1 if g else 2 if l is None and r is None else 3)
        assert calc == direct_table(tree)
        count += 1
    print("direct_unrestricted_endpoint_table_checks",count,flush=True)

def closure(targeted):
    # For equal exposed degrees and used target count, an actual disk
    # realizing a smaller table dominates one realizing a larger table.
    # Join/finish are monotone, so worst-case antichains suffice. At a fixed
    # point, every finite tree dominates a retained witness by induction.
    cutoff = 6 if targeted else 3
    states = {(1,1,0):{LEAF:None}}
    total = Counter()
    roundno = 0
    while True:
        roundno += 1
        snapshot = [(a,b,t,A,tree) for (a,b,t),D in states.items() for A,tree in D.items()]
        changed = False
        for a,b,t,A,left in snapshot:
            for c,d,u,B,right in snapshot:
                if t+u>3:
                    continue
                total["ordered_joins"] += 1
                for guard in (False,True):
                    dz = min(cutoff,b+c+guard)
                    dx,dy = min(cutoff,a+1+guard),min(cutoff,d+1+guard)
                    if guard:
                        options = [(-1,False)]
                    elif not targeted or dz<=3:
                        options = [(min(3,dz),False)]
                    elif dz<=5 and t+u<3:
                        options = [(0,False),(3,True)]
                    else:
                        options = [(0,False)]
                    for k,mark in options:
                        v = t+u+mark
                        H = join(A,B,k)
                        total["transitions"] += 1
                        bucket = states.setdefault((dx,dy,v),{})
                        if any(h & H == h for h in bucket):
                            continue
                        tree = (guard,mark,left,right)
                        for targets in (((),(0,),(-1,),(0,-1)) if targeted else ((),)):
                            if v+len(targets)>3:
                                continue
                            if any(not (4<=(dx if i==0 else dy)<=5) for i in targets):
                                continue
                            kx = min(3,dx) if not targeted or dx<=3 or 0 in targets else 0
                            ky = min(3,dy) if not targeted or dy<=3 or -1 in targets else 0
                            if not can_finish(H,kx,ky):
                                print("failed finish targeted",targeted,"round",roundno,
                                      "tree",tree,"endmarks",targets,flush=True)
                                independent_check(tree,targets,targeted)
                                return False
                        for h in tuple(bucket):
                            if h & H == H:
                                del bucket[h]
                        bucket[H] = tree
                        changed = True
        print("targeted",targeted,"round",roundno,"states",sum(map(len,states.values())),
              "distinct_tables",len({h for D in states.values() for h in D}),
              "transitions",total["transitions"],"elapsed",round(monotonic()-start,1),flush=True)
        if not changed:
            if not targeted:
                print("fixed_point_(left_degree,right_degree,table_hex)",
                      [(a,b,hex(H)) for (a,b,_),D in sorted(states.items()) for H in sorted(D)],
                      flush=True)
            else:
                print("targeted_fixed_point_by_internal_target_count",
                      {t:sum(len(D) for (_,_,u),D in states.items() if u==t)
                       for t in range(4)},flush=True)
            return True

start = monotonic()
crosscheck()
if closure(False):
    print("No pair or triple blockage, even taking every star simultaneously,",
          "for arbitrary polygon triangulation trees and arbitrary triangular-face guard sets.")
else:
    closure(True)
```
