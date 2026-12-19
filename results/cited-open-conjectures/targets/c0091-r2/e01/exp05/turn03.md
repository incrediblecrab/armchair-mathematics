```python
from itertools import combinations, permutations
from collections import Counter
import networkx as nx
from pysat.solvers import Minisat22
from time import monotonic
from random import Random

# Try to certify ALL lengths at once. Cut the cycle into blocks of 20.
# At each cut prescribe colours for endpoints of all crossing edges, as
# a function only of WHICH edges cross. Test whether every possible
# intervening block can then be completed, with no lookahead beyond it.
L = 20
S = (4, -4, 6, -6)
rng = Random(4108)
start = monotonic()

def frontiers(i=-6, used=(), pairs=()):
    if i == 0:
        yield pairs
        return
    yield from frontiers(i+1, used, pairs)
    for s in (4,6):
        j = i+s
        if j >= 0 and j not in used:
            yield from frontiers(i+1, used+(j,), pairs+((i,j),))

F = list(frontiers())
index = {f:i for i,f in enumerate(F)}
G = nx.DiGraph()
T = [[] for _ in F]
for a,f in enumerate(F):
    ends = {v:u for u,v in f}
    for s in ((ends[0],) if 0 in ends else (4,6)):
        if s > 0 and s in ends:
            continue
        g = f + (((0,s),) if s>0 else ())
        b = index[tuple((u-1,v-1) for u,v in g if v>0)]
        T[a].append((s,b))
        G.add_edge(a,b)
comp = {a:min(c) for c in nx.strongly_connected_components(G) for a in c}
T = [[(s,b) for s,b in ts if comp[a]==comp[b]] for a,ts in enumerate(T)]
active = [a for a,ts in enumerate(T) if ts]
loc = [sorted({-1,0}.union(*(set(e) for e in f))) for f in F]
print('cyclic frontiers',len(active),'components',Counter(comp[a] for a in active),flush=True)

# At cuts 20 sites apart the same residue modulo 4 recurs. Keep only
# block transitions that themselves lie on cycles of blocks.
def blocks(a, d=()):
    if len(d)==L:
        yield a,d
    else:
        for s,b in T[a]:
            yield from blocks(b,d+(s,))
B = nx.DiGraph()
words = []
for a in active:
    for b,d in blocks(a):
        B.add_edge(a,b)
        words.append((a,b,bytes(S.index(s) for s in d)))
bc = {a:min(c) for c in nx.strongly_connected_components(B) for a in c}
words = [(a,b,d) for a,b,d in words if bc[a]==bc[b]]
print('block components',Counter(bc.values()),'blocks',len(words),flush=True)

def row_alloc(solver, top):
    q = tuple(range(top[0]+1,top[0]+5))
    top[0] += 4
    solver.add_clause(q)
    for a,b in combinations(q,2):
        solver.add_clause([-a,-b])
    return q

rain = list(permutations(range(4),3))
def vertex(sol,V,i,s,guard=()):
    A,B,C,D = [V[j] for j in (i,i-1,i+1,i+s)]
    for E in (B,C,D):
        for a,b in zip(A,E):
            sol.add_clause([*guard,-a,-b])
    for b,c,d in zip(B,C,D):
        sol.add_clause([*guard,-b,-c,-d])
    for x,y,z in rain:
        sol.add_clause([*guard,-B[x],-C[y],-D[z]])

def test_component(group):
    words_here = [w for w in words if bc[w[0]]==group]
    rng.shuffle(words_here)
    aa = sorted({a for a,b,d in words_here})
    with Minisat22() as master, Minisat22() as oracle:
        mt,ot = [0],[0]
        M = {(a,j):row_alloc(master,mt) for a in aa for j in loc[a]}
        for a in aa:
            master.add_clause([M[a,-1][0]])
            master.add_clause([M[a,0][1]])
            for u,v in F[a]:
                for x,y in zip(M[a,u],M[a,v]):
                    master.add_clause([-x,-y])

        O = {j:row_alloc(oracle,ot) for j in range(-6,L+6)}
        switch = {}
        for i in range(L):
            for t,s in enumerate(S):
                ot[0] += 1
                switch[i,t] = ot[0]
                vertex(oracle,O,i,s,(-ot[0],))
        used = set()
        for it in range(1001):
            if monotonic()-start > 240:
                return ('timeout',it,len(used))
            master.conf_budget(180000)
            sat = master.solve_limited()
            if sat is not True:
                return ('no such fixed interface' if sat is False else 'conflict budget',it,len(used))
            pos = {x for x in master.get_model() if x>0}
            col = {key:next(c for c,x in enumerate(q) if x in pos) for key,q in M.items()}
            left = {a:[O[j][col[a,j]] for j in loc[a]] for a in aa}
            right = {a:[O[L+j][col[a,j]] for j in loc[a]] for a in aa}
            bad = 0
            scanned = 0
            for wi,(a,b,d) in enumerate(words_here):
                if wi in used:
                    continue
                ass = [switch[i,t] for i,t in enumerate(d)] + left[a] + right[b]
                scanned += 1
                if oracle.solve(assumptions=ass):
                    continue
                used.add(wi)
                # Retain this entire block constraint for future candidates.
                V = {j:M[a,j] for j in loc[a]}
                V.update((L+j,M[b,j]) for j in loc[b])
                for i in range(L):
                    if i not in V:
                        V[i] = row_alloc(master,mt)
                for i,t in enumerate(d):
                    vertex(master,V,i,S[t])
                bad += 1
                if bad == 10:
                    break
            if not bad:
                return ('CERTIFIED',len(words_here),it,len(used),
                        [(a,''.join(str(col[a,j]) for j in loc[a])) for a in aa])
            if it in (0,5,20,50):
                print('refinement',group,it,'training',len(used),'scanned',scanned,flush=True)

for group in sorted(set(bc.values()), key=lambda c:sum(bc[a]==c for a,b,d in words)):
    if monotonic()-start > 235:
        break
    print('result',group,test_component(group),flush=True)
```
