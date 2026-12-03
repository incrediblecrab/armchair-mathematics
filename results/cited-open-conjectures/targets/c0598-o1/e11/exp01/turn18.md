```python
from itertools import combinations, product, combinations_with_replacement
from functools import reduce
from operator import or_, and_
from collections import Counter
from time import monotonic
from pysat.solvers import Glucose4
import networkx as nx

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def union(xs):
    return reduce(or_, xs, 0)

def paths(A):
    V = (1<<len(A))-1
    N = [s|1<<i for i,s in enumerate(A)]
    def walk(p,av):
        if len(p)==5:
            for j in bits(A[p[-1]]&av):
                if j>p[0]:
                    yield p+(j,)
        else:
            for j in bits(A[p[-1]]&av):
                yield from walk(p+(j,),av&~N[p[-1]])
    for i in range(len(A)):
        yield from walk((i,),V^(1<<i))

def certify(A):
    n = len(A)
    V = (1<<n)-1
    N = [a|1<<i for i,a in enumerate(A)]
    T = (0,1,2)
    assert not next(paths(A),None)
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from((i,j) for i in range(n) for j in bits(A[i]) if j>i)
    statuses = []
    for k in range(3):
        a,b = T[:k]+T[k+1:]
        rem = V&~(N[a]|N[b])
        R = g.subgraph(list(bits(rem)))
        cc = nx.node_connected_component(R,5)
        safe = [rem&~s for s in N]
        x = safe
        while True:
            w = [union(N[j] for j in bits(s)) for s in x]
            y = [reduce(and_,(w[j] for j in bits(N[i])),s) for i,s in enumerate(safe)]
            if y==x:
                break
            x = y
        statuses.append((not nx.is_chordal(R.subgraph(cc)),bool(x[T[k]]&32)))
    triples = list(combinations_with_replacement(range(n),3))
    safe = {t:V&~union(N[c] for c in t) for t in triples}
    moves = {t:{tuple(sorted(p)) for p in product(*(bits(N[c]) for c in t))} for t in triples}
    x = safe
    hist = []
    while True:
        hist.append(sum(s.bit_count() for s in x.values()))
        w = {t:union(N[j] for j in bits(s)) for t,s in x.items()}
        y = {t:reduce(and_,(w[u] for u in moves[t]),s) for t,s in safe.items()}
        if y==x:
            return statuses,hist
        x = y

# General graphs, NOT substitutions. C=(1,2,3) slides to T=(0,1,2).
# The private start 4 at omitted vertex 0 must move to a private reply 5
# at newly omitted vertex 3. For each pair frozen in T, its component H
# containing 5 cannot be dominated by 5: the mobile cop can walk to 5.
# Hence an induced path 5-x-y must exist inside EACH of the three H's.
# At most six additional vertices suffice for these three obligations;
# roles can coincide with seed vertices or each other. This gives an
# order-independent obstruction search, not an order cutoff on the game.
def experiment(name,D,deadline):
    n = 12
    S = Glucose4()
    ids = {}
    def var(t):
        if t not in ids:
            ids[t] = len(ids)+1
        return ids[t]
    def e(i,j):
        assert i!=j
        return var(('edge',min(i,j),max(i,j)))
    old = set(tuple(sorted(t)) for t in D+[(0,4),(3,5),(4,5)])
    for i,j in combinations(range(n),2):
        v = e(i,j)
        if j<6:
            S.add_clause([v if (i,j) in old else -v])
    assert any(all(i==j or tuple(sorted((i,j))) in old
                   for i,j in zip((1,2,3),t)) for t in __import__('itertools').permutations((0,1,2)))
    for i in range(6,n):
        S.add_clause([e(i,j) for j in range(4)])
    # Pad small witnesses with independent false twins of 4. This preserves
    # every marked triangle-clean condition, domination, and P6-freeness.
    clean = [var(('clean',i)) for i in range(6)]
    for i in range(6):
        for j,k in combinations([v for v in range(n) if v!=i],2):
            S.add_clause([-clean[i],-e(i,j),-e(i,k),-e(j,k)])
    for a,b in combinations((0,1,2),2):
        choices = []
        avail = sorted(set(range(n))-{a,b,5})
        for x,y in product(avail,repeat=2):
            if x==y:
                continue
            w = var(('path',a,b,x,y))
            choices.append(w)
            for lit in [e(5,x),e(x,y),-e(5,y),-e(a,x),-e(b,x),-e(a,y),-e(b,y)]:
                S.add_clause([-w,lit])
        S.add_clause(choices)
    sat = {}
    uns = []
    numcuts = 0
    unknown = []
    for s in sorted(range(64),key=lambda t:(-t.bit_count(),t)):
        if any(s&u==s for u in sat) or any(s&u==u for u in uns):
            continue
        while monotonic()<deadline:
            S.conf_budget(2500)
            ok = S.solve_limited(assumptions=[clean[j] for j in bits(s)])
            if ok is None:
                continue
            if not ok:
                core = S.get_core() or []
                u = sum(1<<j for j in range(6) if clean[j] in core)
                assert u&s==u
                uns.append(u)
                break
            pos = {k for k in S.get_model() if k>0}
            A = [sum(1<<j for j in range(n) if j!=i and e(i,j) in pos) for i in range(n)]
            add = 0
            for p in paths(A):
                S.add_clause([(-1 if A[i]>>j&1 else 1)*e(i,j)
                              for i,j in combinations(p,2) if max(i,j)>=6])
                add += 1
                if add==50:
                    break
            numcuts += add
            if not add:
                trueclean = sum(1<<i for i in range(6) if
                                not any(A[i]&A[j] for j in bits(A[i])))
                assert trueclean&s==s
                sat[trueclean] = A
                break
        else:
            unknown.append(s)
    U = sorted({s for s in uns if not any(t!=s and t&s==t for t in uns)})
    Y = sorted(s for s in sat if not any(s!=t and t&s==s for t in sat))
    print(name,"minimal forbidden clean sets; maximal realizable clean sets; unknown; P6 cuts:",
          [list(bits(s)) for s in U],[list(bits(s)) for s in Y],unknown,numcuts,flush=True)
    for s in Y:
        A = sat[s]
        print("clean",list(bits(s)),"earlier-neighbor masks",
              [a&((1<<i)-1) for i,a in enumerate(A)],
              "(rooted hole, exact frozen evasion) per mobile 0,1,2; unrestricted 3-cop states",
              certify(A),flush=True)
    S.delete()

for name,D in [('square',[(0,1),(1,3),(2,3),(0,2)]),
               ('claw omit leaf',[(0,1),(1,2),(1,3)]),
               ('claw omit center',[(0,1),(0,2),(0,3)]),
               ('diamond',[(0,1),(0,2),(1,2),(1,3),(2,3)])]:
    experiment(name,D,monotonic()+48)
```
