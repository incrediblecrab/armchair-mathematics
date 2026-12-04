```python
from itertools import permutations
from functools import cache
from collections import Counter
from math import gcd

bases = {
    5: [(1,3,21),(3,3,9),(3,3,21)],
    6: [(3,3,53),(5,5,57),(7,9,36),(7,9,37),(7,11,26),(9,9,9),
        (9,9,11),(9,9,15),(9,9,29),(9,11,13)],
    7: [(1,7,109),(1,23,105),(3,3,109),(3,7,109),(3,15,41),(3,15,89),
        (3,19,107),(3,23,105),(7,7,59),(7,7,86),(7,7,89),(7,7,118),
        (7,11,77),(7,23,58),(7,23,116),(7,27,85),(11,15,89),(15,27,90)]
}

def scan(q, bases):
    F = (1 << q)-1
    R = [tuple(((b << s) | (b >> (q-s))) & F for s in range(q)) for b in range(F+1)]
    neck = [min(v) for v in R]
    U = [[sum(1 << (u*i % q) for i in range(q) if b >> i & 1)
          for b in range(F+1)] for u in range(1,q) if gcd(u,q)==1]
    neg = U[-1]
    @cache
    def cov(key):
        a,b,c = key
        return sum(m.bit_count() for m in key) >= q and any(
            a | y | z == F for y in R[b] for z in R[c])
    def covers(a,b,c):
        return cov(tuple(sorted((neck[a],neck[b],neck[c]))))
    def path(N):
        def step(v,avail,left):
            opts = (N[v] ^ (1 << v)) & avail
            if left == 1:
                return bool(opts)
            tail = avail & ~N[v]
            while opts:
                bit = opts & -opts
                opts ^= bit
                if step(bit.bit_length()-1,tail,left-1):
                    return True
            return False
        return any(step(i*q,(1 << len(N))-1,5) for i in range(len(N)//q))
    counts = Counter()
    free = []
    for T in bases:
        x,y,z = T
        H = ((F,x,neg[z]),(neg[x],F,y),(z,neg[y],F))
        rings = set()
        for a1 in range(1,q):
            for b0 in range(q):
                for b1 in range(q):
                    if b0 == b1 or any(bool(x >> ((v-u)%q) & 1) != (u==a1 and v==b0)
                                for u in (0,a1) for v in (b0,b1)):
                        continue
                    for c0 in range(q):
                        for c1 in range(q):
                            if c0 == c1 or any(bool(y >> ((v-u)%q) & 1) != (u==b1 and v==c0)
                                     for u in (b0,b1) for v in (c0,c1)):
                                continue
                            if any(bool(z >> ((v-u)%q) & 1) != (u==c1 and v==0)
                                   for u in (c0,c1) for v in (0,a1)):
                                continue
                            t = (1 | 1<<a1, 1<<b0 | 1<<b1, 1<<c0 | 1<<c1)
                            rings.update(tuple(R[h][s] for h in t) for s in range(q))
        assert rings
        rings = sorted(rings)
        avoid = []
        for i in range(3):
            single = [sum(1<<j for j,t in enumerate(rings) if not t[i] & (1<<v)) for v in range(q)]
            vals = [(1<<len(rings))-1]
            for m in range(1,F+1):
                bit = m & -m
                vals.append(vals[m^bit] & single[bit.bit_length()-1])
            avoid.append(vals)

        auto = []
        for p in permutations(range(3)):
            for u in U:
                for s in range(q):
                    if R[u[x]][s] != H[p[0]][p[1]]:
                        continue
                    for t in range(q):
                        if (R[u[y]][(t-s)%q] == H[p[1]][p[2]] and
                            R[u[z]][(-t)%q] == H[p[2]][p[0]]):
                            auto.append((p,u,(0,s,t)))
        def dcanon(a,b,c):
            return min(zip(R[a],R[b],R[c]))
        def images(e):
            for p,u,shift in auto:
                h = [0]*3
                for i in range(3):
                    h[p[i]] = R[u[e[i]]][shift[i]]
                yield dcanon(*h)
        ell = []
        for i in range(3):
            j,k = (d for d in range(3) if d!=i)
            ell.append([h for h in range(F+1) if not covers(H[j][i],H[k][i],h)])
        baseN = [sum(R[H[i][j]][v] << (j*q) for j in range(3))
                 for i in range(3) for v in range(q)]
        assert not path(baseN)
        used = set()
        for a in ell[0]:
            if a != neck[a]:
                continue
            stab = [s for s in range(q) if R[a][s]==a]
            for b in ell[1]:
                if any(R[b][s]<b for s in stab):
                    continue
                stab2 = [s for s in stab if R[b][s]==b]
                ab = avoid[0][a] & avoid[1][b]
                for c in ell[2]:
                    if not a|b|c or any(R[c][s]<c for s in stab2):
                        continue
                    e = (a,b,c)
                    if e in used or covers(a,b,c):
                        continue
                    orbit = set(images(e))
                    assert e in orbit
                    used.update(orbit)
                    counts["connected no rainbow"] += 1
                    if not ab & avoid[2][c]:
                        continue
                    counts["also missed cycle"] += 1
                    N = [h | (R[neg[e[v//q]]][v%q] << (3*q)) for v,h in enumerate(baseN)]
                    N += [F << (3*q) | sum(R[e[i]][v] << (i*q) for i in range(3)) for v in range(q)]
                    if path(N):
                        continue
                    counts["also P6-free"] += 1
                    full = (1 << (4*q))-1
                    if any(N[i*q] | N[j] | N[k] == full for i in range(4)
                           for j in range(4*q) for k in range(j,4*q)):
                        counts["repeated-layer domination"] += 1
                        continue
                    counts["game needed"] += 1
                    free.append((T,e))
    print("q",q,"marked-D four-layer mask orbits",dict(counts),
          "game inputs [D_AB,D_BC,D_CA ; D_DA,D_DB,D_DC]",free[:50],flush=True)

for q, ts in bases.items():
    scan(q,ts)
```
