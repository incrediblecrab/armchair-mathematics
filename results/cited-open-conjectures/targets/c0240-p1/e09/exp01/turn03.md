```python
from itertools import product, combinations
from math import gcd
from collections import Counter

# Certify the finite-core cutoff using unsaturated integer minors.
# Modulo h the five representatives have four free coordinates.
E = [(0, 0, 0, 0)] + [tuple(int(i == j) for j in range(4)) for i in range(4)]
def sub(x, y):
    return tuple(a-b for a,b in zip(x,y))
labels = {sub(sub(x,y),z) for x,y,z in product(E, repeat=3)}
rows = sorted({min(sub(x,y),sub(y,x)) for x,y in combinations(labels,2)})
ij = list(combinations(range(4),2))
ijk = list(combinations(range(4),3))
idx = {p:i for i,p in enumerate(ij)}
def wedge2(a,b):
    return tuple(a[i]*b[j]-a[j]*b[i] for i,j in ij)
def wedge3(ab,c):
    return tuple(ab[idx[i,j]]*c[k]-ab[idx[i,k]]*c[j]+ab[idx[j,k]]*c[i]
                 for i,j,k in ijk)
def wedge4(abc,d):
    return abc[0]*d[3]-abc[1]*d[2]+abc[2]*d[1]-abc[3]*d[0]

# Three distinct arrows for one nonzero odd-order displacement form
# a directed three-cycle, a length-three path, or a two-path plus an edge.
templates = {
    "cycle": ((0,1),(1,2),(2,0)),
    "path": ((0,1),(1,2),(2,3)),
    "path+edge": ((0,1),(1,2),(3,4))
}
from itertools import permutations
def canon(edges):
    return min(tuple(sorted((p[i],p[j]) for i,j in edges))
               for p in permutations(range(5)))
triples = set()
for es in combinations(permutations(range(5),2),3):
    if (len({i for i,j in es}) == len({j for i,j in es}) == 3
        and not any((j,i) in es for i,j in es)):
        triples.add(canon(es))
assert triples == {canon(es) for es in templates.values()}
print("shift labels, nonzero unoriented relation rows, arrow templates:",
      len(labels),len(rows),len(triples))

# For r independent chosen rows, let Delta_j be the gcd of their
# j-minors. The exponent of their torsion is Delta_r/Delta_(r-1).
# Any remaining equality rows in the same rational span quotient that
# torsion, so the cyclic core order modulo h divides this exponent.
possible_q = set()
for name,es in templates.items():
    u,v,w = (sub(E[j],E[i]) for i,j in es)
    a,b = sub(v,u),sub(w,u)
    ab = wedge2(a,b)
    tab = {r:Counter() for r in (2,3,4)}
    maxima = {r:0 for r in tab}
    def record(r,dr,prev):
        assert dr and prev and dr%prev == 0
        exp = dr//prev
        tab[r][exp] += 1
        maxima[r] = max(maxima[r],dr)
        possible_q.update(q for q in range(5,exp+1,2) if exp%q==0)
    gab = gcd(*ab)
    record(2,gab,gcd(*a,*b))
    triples_ab = [wedge3(ab,c) for c in rows]
    acs = [wedge2(a,c) for c in rows]
    bcs = [wedge2(b,c) for c in rows]
    for i,c in enumerate(rows):
        abc = triples_ab[i]
        g = gcd(*abc)
        if not g:
            continue
        ac,bc = acs[i],bcs[i]
        record(3,g,gcd(gab,*ac,*bc))
        for j in range(i+1,len(rows)):
            d = rows[j]
            det = abs(wedge4(abc,d))
            if det:
                record(4,det,gcd(g,*triples_ab[j],*wedge3(ac,d),*wedge3(bc,d)))
    print(name, "rank 2/3/4: (independent extensions, max torsion order, max exponent)",
          [(sum(tab[r].values()),maxima[r],max(tab[r])) for r in tab])
print("all possible odd cyclic torsion-image orders modulo h with >=5 fibers:",
      sorted(possible_q))
assert possible_q <= set(range(5,28,2))
```
