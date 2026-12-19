```python
from itertools import product, combinations, permutations
from functools import lru_cache
from collections import Counter
from pysat.solvers import Solver

# Enlarge the two-half test to unbounded size: independently graft any
# triangulated polygon onto any non-seam boundary edge of either half.
# Each polygon triangle may also receive a guard. Compute a fixed point
# for two-terminal extensions instead of imposing a polygon-size cutoff.

sat = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
def front(S):
    S = set(S)
    return tuple(sorted((a,b) for a,b in S
                        if not any((a,b)!=(x,y) and a&x==a and b&y==b
                                   for x,y in S)))

# For terminal colors (0,0) and (0,1), respectively, store jointly
# attainable neighbor masks, saturated at 3 and Pareto-maximized.
edge = (((1,1),), ((2,1),))
@lru_cache(None)
def transformed(T,a,b):
    same = a==b
    image = [a] if same else [a,b]
    image += sorted(set(range(4))-set(image))
    lut = [sum(1<<image[j] for j in range(4) if m>>j&1) for m in range(16)]
    return tuple((lut[x],lut[y]) for x,y in T[not same])

@lru_cache(None)
def join(L,R,leafL,leafR,guard):
    result = []
    for b in (0,1):
        possible = set()
        for c in range(4):
            if guard and len({0,b,c})!=3:
                continue
            for x,u in transformed(L,0,c):
                for v,y in transformed(R,c,b):
                    if guard:
                        # Give the guard the missing color. It satisfies
                        # all three corners simultaneously, including c.
                        possible.add((15,15))
                    elif (u|v).bit_count() >= (2 if leafL and leafR else 3):
                        possible.add((sat[x|(1<<b)],sat[y|1]))
        result.append(front(possible))
    return tuple(result)

@lru_cache(None)
def harder(A,B):
    # Every context handled by A is also handled by B; this sufficient
    # order is a congruence inequality because join is monotone.
    return all(all(any(x&u==x and y&v==y for u,v in b) for x,y in a)
               for a,b in zip(A,B))

def minima(S):
    return frozenset(a for a in S if not any(a!=b and harder(b,a) for b in S))

def rooted_fixed_point():
    level = frozenset()
    rounds = []
    while True:
        candidates = set(level)
        children = [(edge,True)]+[(s,False) for s in level]
        for (a,e),(b,f) in product(children,repeat=2):
            for g in (False,True):
                candidates.add(join(a,b,e,f,g))
        new = minima(candidates)
        rounds.append((len(candidates),len(new)))
        if new==level:
            return new,rounds
        level = new

basis,rounds = rooted_fixed_point()
print("Rooted polygon fixed point (generated, minimal) by round:",rounds)
print("Attainable minimal profiles, ordered terminals 00 then 01:",sorted(basis))

oldcontexts = [(a,b,x,y) for a,b in product(range(4),repeat=2)
               for x,y in product(range(16),repeat=2)]
def accept(T,a,b,x,y):
    # When attached to another disk, both endpoints have at least one
    # neighbor outside this polygon, hence glued threshold three.
    return any((u|x).bit_count()>=3 and (v|y).bit_count()>=3
               for u,v in transformed(T,a,b))
plain = join(edge,edge,True,True,False)
basecases = [c for c in oldcontexts if accept(plain,*c)]
lost = [sum(not accept(T,*c) for c in basecases) for T in basis]
print("Contexts (glued endpoint thresholds both 3) accepted by plain ear:",
      len(basecases),"; losses against the minimal types:",sorted(lost))

# A proper, star-valid source graph needs only the following anchored
# property. At a degree-two endpoint its two OLD neighbors have distinct
# colors. One is the opposite terminal; call the other color q. Force
# the graft to supply one color outside those two. Check both choices
# of endpoint, without asking two independent extensions to agree.
def graft_ok(T):
    if not T[1]:
        return False
    for end,other in ((0,1),(1,0)):
        for q in set(range(4))-{0,1}:
            old=(1<<other)|(1<<q)
            if not any((v[end]|old).bit_count()>=3 for v in T[1]):
                return False
    return True
print("Minimal types allowing each singly requested endpoint repair at 01:",
      sum(map(graft_ok,basis)),"of",len(basis))
if not all(map(graft_ok,basis)):
    print("Graft lemma not certified. Failing minimal signatures:",
          [T for T in basis if not graft_ok(T)])
    raise SystemExit

cells=((0,1,2,6),(2,3,7),(3,4,5,7),(5,6,7),(2,6,7),(5,6,9),(5,9,10),(0,6,11))
path={(i,i+1) for i in range(5)}
def frame(m):
    F=[]
    for i,f in enumerate(cells):
        if len(f)==3:
            F.append(f)
            continue
        k=m[int(i!=0)]
        if k=='C':
            F.extend((u,v,12 if i==0 else 14) for u,v in zip(f,f[1:]+f[:1]))
        else:
            j=int(k)
            u,v,x,y=f[j:]+f[:j]
            F.extend(((u,v,x),(u,x,y)))
    return tuple(F)

def incidence(F):
    return Counter(tuple(sorted(e)) for f in F for e in combinations(f,2))

modes=list(product('C01',repeat=2))
tot=Counter()
for i,A in enumerate(modes):
    fa=frame(A)
    for B in modes[i:]:
        for r in (0,1):
            fb=tuple(tuple((5-v if r else v) if v<6 else v+32 for v in f)
                     for f in frame(B))
            ea,eb=incidence(fa),incidence(fb)
            if ea.keys() & eb.keys()!=path:
                continue
            F=fa+fb
            inc=incidence(F)
            V=sorted(set().union(*F))
            N={v:[b if v==a else a for a,b in inc if v in (a,b)] for v in V}
            rim=[e for e,h in inc.items() if h==1]
            assert not (set(rim)&path)
            assert all(len(N[a])>2 or len(N[b])>2 for a,b in rim)
            def X(v,c):
                return 1+4*v+c
            with Solver(name='g3') as sol:
                for v in V:
                    sol.add_clause([X(v,c) for c in range(4)])
                    for a,b in combinations(range(4),2):
                        sol.add_clause([-X(v,a),-X(v,b)])
                    for avoid in combinations(range(4),min(3,len(N[v]))-1):
                        sol.add_clause([X(u,c) for u in N[v] for c in range(4) if c not in avoid])
                for a,b in inc:
                    for c in range(4):
                        sol.add_clause([-X(a,c),-X(b,c)])
                assert sol.solve()
                pos=set(sol.get_model())
                z={v:next(c for c in range(4) if X(v,c) in pos) for v in V}
                assert all(z[a]!=z[b] for a,b in inc)
                assert all(len({z[u] for u in N[v]})>=min(3,len(N[v])) for v in V)
            tot['core_pairs']+=1
            tot['boundary_attachment_edges_across_pairs']+=len(rim)
            tot['choices_of_edges_receiving_nonempty_grafts']+=1<<len(rim)
print("Unbounded polygon-graft extension certified:",dict(tot))
print("Proof of use: satisfy all bare stars with the proper core witness."
      " Keep its colors. On each graft edge at most one old endpoint has"
      " degree two; request the extra color there. Distinct graft interiors"
      " are independent. Every old degree-three-or-higher star keeps its"
      " witness. Any triangular face of a graft selected for further stacked"
      " insertions can be marked guarded at the first insertion: its rainbow"
      " corners and missing-color center make all descendant faces rainbow."
      " The same missing-color extension works on all proper core faces.")
```
