```python
from itertools import combinations, permutations
from functools import reduce
from operator import xor
import networkx as nx
import numpy as np

# Relax full translation symmetry to a common hyperplane of translations.
# Its two cosets give four circulant blocks, with independently chosen shifts.
V = tuple(range(16))
A = (1,2,4,8,15)
Cs = [(1,2,4,8,15),(1,2,4,9,14),(1,2,5,10,12),
      (1,3,5,9,14),(1,3,5,10,13),(3,5,7,10,11)]
def stabsets(C):
    H = nx.Graph()
    H.add_nodes_from(V)
    H.add_edges_from((x,x^s) for x in V for s in C)
    return [frozenset(I) for I in nx.find_cliques(nx.complement(H))]
def maps(p):
    return tuple(reduce(xor,(p[i] for i in range(4) if x>>i&1),0) for x in V)
aut = [maps(p) for p in permutations(A,4)]
FA = stabsets(A)
def translate(S,t):
    return frozenset(x^t for x in S)
def reps(family,U):
    rest = set(family)
    out = []
    while rest:
        S = min(rest,key=lambda s:tuple(sorted(s)))
        out.append(S)
        rest -= {translate(S,t) for t in U}
    return out

solved = set()
tried = 0
for C in Cs:
    FC = stabsets(C)
    autC = [g for g in aut if set(g[x] for x in C) == set(C)]
    hyperplanes = {frozenset(x for x in V if not ((x&h).bit_count()%2)) for h in range(1,16)}
    while hyperplanes:
        U = min(hyperplanes,key=lambda s:tuple(sorted(s)))
        hyperplanes -= {frozenset(g[x] for x in U) for g in autC}
        q = min(set(V)-U)
        T = sorted(U)
        tried += 1
        for b in sorted({4,13}-solved):
            d = min(b,16-b)
            # b=13: smaller maximal rectangles have area <=20. Only the
            # 5-by-5 rectangles need >=4 edges in the complementary host.
            F = [S for S in FA if b==4 or len(S)==5]
            G = [S for S in FC if b==4 or len(S)==5]
            pairs = [(I,J) for I in reps(F,U) for J in G]
            pairs.sort(key=lambda t: -len(t[0])*len(t[1]))
            core = sum(len(I)==len(J)==5 for I,J in pairs)
            assert core==32
            mats = {}
            for i,j in [(0,0),(1,1),(0,1),(1,0)]:
                mats[i,j] = np.array([[sum((x^((i^j)*q)^t) in J
                    for x in I if int(x not in U)==i) for I,J in pairs] for t in T],
                    dtype=np.int16)
            for a in range(d+1):
                Ds = list(map(frozenset,combinations(T,a)))
                Os = list(map(frozenset,combinations(T,d-a)))
                # A global translation on the right can normalize block (0,0).
                Ns = reps(Ds,U)
                def loads(sets,i,j):
                    choices = np.array([[int(t in s) for t in T] for s in sets],dtype=np.int16)
                    return choices @ mats[i,j]
                l00,l11,l01,l10 = (loads(Ns,0,0),loads(Ds,1,1),loads(Os,0,1),loads(Os,1,0))
                off = (l01[:,:core][:,None,:]+l10[:,:core][None,:,:]).reshape(-1,core)
                for ni,u in enumerate(l00):
                    for di,v in enumerate(l11):
                        top = off + (u+v)[:core]
                        good = np.all(top<=7 if b==4 else top>=4,axis=1)
                        for idx in np.flatnonzero(good):
                            oi,oj = divmod(int(idx),len(Os))
                            all_loads = u+v+l01[oi]+l10[oj]
                            if b==4 and max(all_loads)>7:
                                continue
                            blocks = [Ns[ni],Os[oi],Os[oj],Ds[di]]
                            H = np.array([[int((x^y^((int(x not in U)^int(y not in U))*q))
                                in blocks[2*int(x not in U)+int(y not in U)]) for y in V] for x in V])
                            if b==13: H = 1-H
                            assert min(H.sum(axis=0))==max(H.sum(axis=1))==b
                            value = max(sum(int(H[x,y]) for x in I for y in J) for I in FA for J in FC)
                            assert value=={4:7,13:21}[b]
                            print("GLOBAL OPTIMUM",b,value,"C",C,"row masks",
                                  [sum(int(v)<<y for y,v in enumerate(row)) for row in H],flush=True)
                            solved.add(b)
                            break
                        if b in solved: break
                    if b in solved: break
                if b in solved: break
        if len(solved)==2: break
    if len(solved)==2: break
print("relative factor/hyperplane orbits examined",tried,
      "targets unattained in this class",sorted({4,13}-solved))
```
