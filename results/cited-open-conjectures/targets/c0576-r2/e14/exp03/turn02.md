```python
from itertools import combinations
from functools import cache
from collections import Counter
from math import comb, factorial, prod

# Independent check using the F_2 realization and (1.3), without the K-ring
# monomial indicator. Flats are masks with bit p denoting even-weight word p.
pts = tuple(p for p in range(1, 64) if p.bit_count() % 2 == 0)
def mask(ps):
    return sum(1 << p for p in ps if p)

level = {frozenset([0])}
rk = {0: 0}
for r in range(1, 5):
    level = {X | frozenset(x ^ p for x in X) for X in level for p in pts if p not in X}
    rk.update((mask(X), r) for X in level)
assert sorted(Counter(rk.values()).items()) == [(0,1),(1,31),(2,155),(3,155),(4,31)]

H = [mask(p for p in pts if not (p & (1 << i))) for i in range(6)]
z = Counter({F: 4 for F in H})
for i, j in combinations(range(6), 2):
    z[H[i] & H[j]] = 2
    z[mask(p for p in pts if ((p >> i) ^ (p >> j)) & 1 == 0)] = 2
assert Counter(z.values()) == {4:6, 2:30}

def polybinom(x, n):
    return prod(x-i for i in range(n)) // factorial(n)

@cache
def corner(pencils):
    a = 6 + len(pencils)
    heights = {F: z[F] + sum(F & L == L for L in pencils) for F in rk}
    active = [F for F in rk if heights[F]]
    above = {P: [(G, rk[G]-rk[P]) for G in active if P != G and P & G == P]
             for P in [0]+active}
    assert all(heights[P] <= heights[G] for P in above for G,c in above[P])

    # In the proper transform of the center for P, the center for G>P
    # has codimension c=rk(G)-rk(P). Its normal bundle is c copies of
    # O(h-sum_{T>G} E_T): each earlier contained center twists the original
    # linear-space normal bundle by its negative exceptional divisor.
    # Adding jE_G gives no Euler correction for 0<j<c; for j>=c the
    # fiber O(-j) contributes in degree c-1 with multiplicity C(j-1,c-1).
    # p is the accumulated hyperplane shift along the chain of centers.
    seq = []
    for m in range(5):
        @cache
        def euler(P, p):
            n = 4-rk[P]
            v = polybinom(n-m*a+p, n)
            for G,c in above[P]:
                v += (-1)**(c-1) * sum(comb(j-1,c-1)*euler(G,p+j)
                                        for j in range(c, m*heights[G]-p+1))
            return v
        seq.append(euler(0,0))
        euler.cache_clear()
    # By (1.4) the fourth forward difference of chi(-mD) is deg(D^4).
    return sum((-1)**i * comb(4,i)*x for i,x in enumerate(seq)), seq[1]

lines = sorted(F for F in rk if rk[F] == 2)
def words(F):
    return tuple(p for p in pts if F & (1 << p))

moves = []
for i in range(5):
    def swap(p):
        return p ^ ((3 << i) if ((p >> i) ^ (p >> (i+1))) & 1 else 0)
    moves.append({L: mask(swap(p) for p in words(L)) for L in lines})

def orbits(items):
    left = set(items)
    while left:
        rep = min(left)
        left.remove(rep)
        todo = [rep]
        orb = [rep]
        while todo:
            x = todo.pop()
            for move in moves:
                y = tuple(sorted(move[L] for L in x))
                if y in left:
                    left.remove(y)
                    orb.append(y)
                    todo.append(y)
        yield rep, orb

v0,q0 = corner(())
print("blowup origin:", (v0,q0))
single = {}
for rep,orb in orbits((L,) for L in lines):
    v,q = corner(rep)
    single.update((L,(v-v0,q-q0)) for L, in orb)
    print("axis:", words(rep[0]), "size", len(orb), "unit corner", (v,q))

mixed = Counter()
norb = npair = 0
minima = {}
for rep,orb in orbits(combinations(lines,2)):
    L,K = rep
    v,q = corner(rep)
    vs,qs = single[L]
    vt,qt = single[K]
    m,e = v-v0-vs-vt, q-q0-qs-qt
    norb += 1
    npair += len(orb)
    mixed[m,e] += len(orb)
    for name,x in [("V11",v),("Q11",q),("Vst",m),("Qst",e),
                   ("Q shifted linear slope",min(qs+e,qt+e))]:
        row = (x,words(L),words(K),(vs,qs),(vt,qt),(m,e),(v,q))
        if name not in minima or row < minima[name]:
            minima[name] = row
print("orbits, pairs:", norb, npair)
print("(Vst,Qst): labelled counts", sorted(mixed.items()))
for name,row in minima.items():
    print("minimum",name,":",row)
```
