```python
from itertools import combinations_with_replacement, permutations
from math import gcd
from functools import cache

def scan(q):
    F = (1 << q) - 1
    R = [tuple(((b << s) | (b >> (q-s))) & F for s in range(q)) for b in range(F+1)]
    neck = [min(r) for r in R]
    shifts = [[i for i,v in enumerate(r) if v == min(r)] for r in R]
    U = [[sum(1 << (i*u % q) for i in range(q) if b >> i & 1)
          for b in range(F+1)] for u in range(1,q) if gcd(u,q) == 1]
    neg = U[-1]
    def gauge(x,y,z):
        return (neck[x], neck[y], min(R[z][(-a-b) % q]
                    for a in shifts[x] for b in shifts[y]))
    def orbit(t):
        result = set()
        for u in U:
            x,y,z = (u[v] for v in t)
            for a,b,c in ((x,y,z),(neg[z],neg[y],neg[x])):
                result.update((gauge(a,b,c), gauge(b,c,a), gauge(c,a,b)))
        return result

    @cache
    def opts(a,b):
        # C6 goes 0,a in layer i then 0,b in i+1. Only a--0 crosses here.
        on = 1 << (-a % q)
        off = 1 | (1 << b) | (1 << ((b-a) % q))
        return [v for v in range(F+1) if v & on and not v & off]

    @cache
    def cover(p,s):
        return any(p | v == F for v in R[neg[s]])

    def p6(t):
        x,y,z = t
        D = ((F,x,neg[z]), (neg[x],F,y), (z,neg[y],F))
        closed = [sum(R[D[i][j]][v] << (q*j) for j in range(3))
                  for i in range(3) for v in range(q)]
        def grow(v,avail,left):
            opts = (closed[v] ^ (1 << v)) & avail
            if left == 1:
                return bool(opts)
            tail = avail & ~closed[v]
            while opts:
                bit = opts & -opts
                opts ^= bit
                if grow(bit.bit_length()-1,tail,left-1):
                    return True
            return False
        return any(grow(i*q,(1 << (3*q))-1,5) for i in range(3))

    seen_gaps, seen_orbits = set(), {}
    no_cover_orbits = tested = free = rooted = rooted_nd = rooted_local = 0
    survivors = []
    for gaps in combinations_with_replacement(range(1,q),3):
        if gaps in seen_gaps:
            continue
        # The dihedral permutations of the three blocks realize all six
        # permutations; reversal negates every gap, removable by global -1.
        seen_gaps.update(tuple(sorted((u*g)%q for g in gaps))
                         for u in range(1,q) if gcd(u,q) == 1)
        a,b,c = gaps
        X,Y,Z = opts(a,b),opts(b,c),opts(c,a)
        rooted += len(X)*len(Y)*len(Z)
        def pair(p,s,prev,nxt):
            if cover(p,s):
                return 0
            # A vertex seeing just its own adjacent cycle pair extends
            # five vertices of the cycle to a P6. The pair itself is
            # already hit by the pinned cross edges.
            return 1 + int(p | R[p][prev] | neg[s] | R[neg[s]][nxt] == F)
        XY = {x:[(y,pair(x,y,a,c)) for y in Y] for x in X}
        YZ = {y:[pair(y,z,b,a) for z in Z] for y in Y}
        ZX = {x:[pair(z,x,c,b) for z in Z] for x in X}
        for x in X:
            for y,xy in XY[x]:
                if not xy:
                    continue
                for z,yz,zx in zip(Z,YZ[y],ZX[x]):
                    if not yz or not zx:
                        continue
                    rooted_nd += 1
                    local = xy == yz == zx == 2
                    rooted_local += local
                    k = gauge(x,y,z)
                    if k not in seen_orbits:
                        o = orbit(k)
                        assert k in o
                        rep = min(o)
                        for h in o:
                            seen_orbits[h] = rep
                        no_cover_orbits += 1
                    if local:
                        h = seen_orbits[k]
                        if h not in tested_set:
                            tested_set.add(h)
                            tested += 1
                            if not p6(h):
                                free += 1
                                survivors.append(h)
    print(q, "pinned tuples after gap symmetries [all,no 2-cover,local]:",
          (rooted, rooted_nd, rooted_local),
          "distinct triangle mask orbits [no 2-cover,local,exact P6-free]:",
          (no_cover_orbits,tested,free), flush=True)
    print("P6-free orbit representatives D_AB,D_BC,D_CA (first 40):",
          sorted(survivors)[:40], flush=True)

for modulus in range(5,10):
    tested_set = set()
    scan(modulus)
```
