```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from time import monotonic
import numpy as np
from pysat.solvers import Glucose4

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def paths6(a):
    def grow(p, avail):
        x = p[-1]
        if len(p) == 6:
            if p[0] < x:
                yield p
            return
        rest = avail & ~a[x] & ~(1 << x)
        for y in bits(avail & a[x]):
            yield from grow(p+(y,), rest)
    for x in range(len(a)):
        yield from grow((x,), (1 << len(a))-1)

def game(a, k):
    n = len(a)
    F = (1 << n)-1
    N = [v | (1 << x) for x,v in enumerate(a)]
    choices = [list(bits(s)) for s in N]
    W = np.full((n,)*k, F, dtype=np.uint32)
    for j in range(k):
        dims = [1]*k
        dims[j] = n
        W &= np.array([F ^ s for s in N], dtype=np.uint32).reshape(dims)
    depth = 0
    while W.all():
        E = np.zeros_like(W)
        for r,s in enumerate(N):
            E |= ((W & np.uint32(s)) != 0).astype(np.uint32) << np.uint32(r)
        for j in range(k):
            T = np.moveaxis(E,j,0)
            E = np.moveaxis(np.stack([np.bitwise_and.reduce(T[ix],axis=0)
                                      for ix in choices]),0,j)
        Z = W & E
        if np.array_equal(Z,W):
            return False, depth, min(int(s).bit_count() for s in W.flat)
        W = Z
        depth += 1
    return True, depth, 0

# Try to realize the sharp value three in the two specified templates.
# A Petersen core is retained wherever possible. Vertices 0,1 are 12,13.
P = list(combinations(range(1,6),2))
pet = [sum(1 << j for j,y in enumerate(P) if set(x).isdisjoint(y)) for x in P]
def add(a,m):
    return [s | (((m >> i) & 1) << len(a)) for i,s in enumerate(a)] + [m]
def sharp(t,base,tag):
    proj = [i for i in range(len(base)) for _ in range(4 if 5 <= i <= 9 else 1)]
    a = [sum(1 << j for j,v in enumerate(proj) if base[u] >> v & 1) for u in proj]
    anti = [x for x in range(2,len(a)) if not ((a[0]|a[1]) >> x & 1)]
    assert len(anti) == t and all(sum(a[x] >> y & 1 for y in anti)==2 for x in anti)
    assert sorted(sum(((a[0] >> x & 1) + 2*(a[1] >> x & 1)) == z
                      for x in range(2,len(a))) for z in (1,2,3)) == [4,8,8]
    assert next(paths6(a),None) is None
    g2,g3 = game(a,2),game(a,3)
    assert not g2[0] and g3[0]
    print("SHARP",t,"base tag",tag,"base adjacency rows",base,
          "blow-up multiplicities 4 on 5..9, 1 elsewhere",
          "2/3-cop (win,depth,min stationary-fixed-point mask size)",g2,g3,flush=True)

sharp(4,add(pet,pet[4]),"false twin of 23")
free = tested = 0
for s in range(1024):
    # Complete 14,23,15 to the cycle 14,23,15,newA,newB.
    a = add(add(pet,(1<<3) | ((s & 31)<<5)),
            (1<<2) | (1<<10) | ((s>>5)<<5))
    tested += 1
    if next(paths6(a),None) is not None:
        continue
    free += 1
    if not game(a,2)[0]:
        sharp(5,a,s)
        break
print("C5 Petersen completions tested/P6-free",tested,free,flush=True)

# Fresh verification of the full size-eight side-board exclusion. No cuts
# from the earlier core computations, no stationary strategy constraints,
# and no preclassified attachment masks are assumed.
P6E = list(combinations(range(6),2))
patterns = set()
for p in permutations(range(6)):
    edges = {tuple(sorted(z)) for z in zip(p,p[1:])}
    patterns.add(sum(1<<j for j,z in enumerate(P6E) if z in edges))
assert len(patterns)==360

@lru_cache(None)
def matching(on,off):
    return [m for m in patterns if m & on == on and not m & off]

def independent(t,budget):
    start = monotonic()
    with Glucose4() as sat:
        top = 1
        sat.add_clause([1])
        def var():
            nonlocal top
            top += 1
            return top
        def cl(*ls):
            if 1 not in ls:
                sat.add_clause([v for v in ls if v != -1])
        B = t+1
        n = B+8
        S = range(B,n)
        A = [[1]*n for _ in range(n)]
        for x,y in combinations(range(n),2):
            if y < B:
                e = 1 if x and y-x in (1,t-1) else -1
            elif x == 0:
                e = 1
            else:
                e = var()
            A[x][y] = A[y][x] = e

        # Sorted masks and a dihedrally maximal first mask lose no labeling.
        # Nonzero first mask is equivalent to connectedness after sorting.
        for x,y in zip(S,list(S)[1:]):
            equal = 1
            for h in range(t,0,-1):
                a,b = A[x][h],A[y][h]
                cl(-equal,a,-b)
                q = var()
                cl(-equal,-a,-b,q)
                cl(-equal,a,b,q)
                equal = q
        for m in range(1<<t):
            orbit = [sum(1<<((d*i+r)%t) for i in bits(m))
                     for r in range(t) for d in (-1,1)]
            if not m or max(orbit) != m:
                cl(*(-A[B][i+1] if m>>i&1 else A[B][i+1] for i in range(t)))

        # W(C,r) is before the cops move. E(D,r) requires a legal reply
        # into W(D). Both implications below are needed only one way.
        W,E = {},{}
        cs = list(combinations_with_replacement(range(n),2))
        for x,y in cs:
            for r in range(n):
                ax,ay = A[x][r],A[y][r]
                w = -1 if 1 in (ax,ay) else var()
                W[x,y,r] = W[y,x,r] = w
                cl(-w,-ax)
                cl(-w,-ay)
            cl(*(W[x,y,r] for r in range(n)))
        for x,y in cs:
            for r in range(n):
                terms = []
                for z in range(n):
                    w,e = W[x,y,z],A[r][z]
                    if -1 in (w,e):
                        continue
                    if e == 1:
                        terms.append(w)
                    else:
                        q = var()
                        cl(-q,w)
                        cl(-q,e)
                        terms.append(q)
                q = var() if terms else -1
                E[x,y,r] = E[y,x,r] = q
                cl(-q,*terms)
        for z in range(n):
            for y in range(n):
                for r in range(n):
                    q = var()
                    for x in range(n):
                        cl(-W[x,y,r],-A[x][z],q)
                    for w in range(n):
                        cl(-q,-A[y][w],E[z,w,r])

        pre = 0
        for Q in combinations(range(n),6):
            if Q[2] >= B:
                continue
            es = [A[Q[i]][Q[j]] for i,j in P6E]
            on = sum(1<<j for j,e in enumerate(es) if e==1)
            off = sum(1<<j for j,e in enumerate(es) if e==-1)
            for m in matching(on,off):
                cl(*(-e if m>>j&1 else e for j,e in enumerate(es) if abs(e)!=1))
                pre += 1
        cuts = models = 0
        while monotonic()-start < budget:
            sat.conf_budget(600)
            ok = sat.solve_limited()
            if ok is None:
                continue
            if not ok:
                print("INDEPENDENT UNSAT",t,"vertices",n,"vars",top,
                      "preloaded path clauses",pre,"lazy models/cuts",models,cuts,
                      "conflicts",sat.accum_stats()["conflicts"],flush=True)
                return
            models += 1
            pos = {e for e in sat.get_model() if e>0}
            a = [sum(1<<j for j,e in enumerate(row) if i!=j and e in pos)
                 for i,row in enumerate(A)]
            cur = 0
            for p in paths6(a):
                cl(*(-A[x][y] if A[x][y] in pos else A[x][y]
                     for x,y in combinations(p,2)))
                cur += 1
            cuts += cur
            if not cur:
                assert not game(a,2)[0]
                print("INDEPENDENT SIDE SURVIVOR",t,a,flush=True)
                return
        print("INDEPENDENT LIMIT",t,"models/cuts/conflicts",models,cuts,
              sat.accum_stats()["conflicts"],flush=True)

independent(4,88)
independent(5,155)
```
