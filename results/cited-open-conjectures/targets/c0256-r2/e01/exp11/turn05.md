```python
from itertools import product
from functools import lru_cache
from collections import Counter
from time import monotonic

deadline = monotonic() + 263

class Budget(Exception):
    pass

def tick():
    if monotonic() > deadline:
        raise Budget

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def rot(m,x,n):
    return (m >> x) | ((m & ((1 << x)-1)) << (n-x))

def scale(m,u,n):
    return sum(1 << ((u*x)%n) for x in bits(m))

def free(m,n):
    for x in bits(m):
        b = m & rot(m,x,n)
        if any(b & rot(b,y,n) for y in bits(b)):
            return False
    return True

def schur(m,n):
    return sum((m & rot(m,x,n)) << (n*x) for x in bits(m))

def cap3(m,n):
    # For every x,2x in the core, each other coset must avoid three
    # consecutive occupied positions on each cycle of the translation by x.
    cap = n
    for x in bits(m):
        if x and m >> ((2*x)%n) & 1:
            cycles = x & -x
            cap = min(cap,cycles*(2*(n//cycles)//3))
    return cap

def run(N):
    M, T = N//8, 5*N//8+1
    emin, dmin = T-N//3, T-N//2
    fmin = emin-N//4
    full = (1<<M)-1
    evens = sum(1<<i for i in range(0,M,2))
    units = range(1,M,2)
    print("N, target, min sizes of E,D,F:", N,T,emin,dmin,fmin,flush=True)

    # Work modulo translations first. Multiplication by a unit is handled
    # separately: the absolute translation of the subgroup core is NOT a symmetry.
    base = {0}
    for H in range(1,M+1):
        for d in range(1,M+1):
            top = min(d,M-d*(H-1))
            if top<=0:
                break
            columns = sum(1<<(d*j) for j in range(H))
            for L in range(1,top+1):
                p = ((1<<L)-1)*columns
                assert p.bit_count()==L*H
                base.add(p)
    base = sorted({min(rot(p,a,M) for a in range(M)) for p in base})
    fs, seen = [], set()
    for p in base:
        tick()
        if p.bit_count()<fmin:
            continue
        for a in range(M):
            f = rot(p,a,M)
            # dmin>M forces some element of D divisible by 4, hence F_even nonempty.
            if f&1 or not f&evens or f in seen or not free(f,M):
                continue
            orb = {scale(f,u,M) for u in units}
            seen.update(orb)
            fs.append((f,len(orb)))
    print("undilated box translation classes; eligible F masks and unit orbits:",
          len(base),len(seen),len(fs),flush=True)
    if not fs:
        return

    @lru_cache(None)
    def holes(p):
        # Bit (x,y) is 1 iff NO translate of {0,x,y,x+y} lies in p.
        h = 0
        for x in range(M):
            b = p & rot(p,x,M)
            if 2*b.bit_count()>M:
                continue
            dif = 0
            for y in bits(b):
                dif |= rot(b,y,M)
                if dif==full:
                    break
            h |= (full^dif) << (M*x)
        return h

    cmin = (T-max(f.bit_count() for f,w in fs)+6)//7
    by_hole = {}
    for p in base:
        tick()
        s = p.bit_count()
        if s>=cmin:
            h = holes(p)
            by_hole[h] = max(s,by_hole.get(h,0))
    all_holes = {}
    for h,s in by_hole.items():
        tick()
        rows = [(x,(h>>(x*M))&full) for x in range(M) if (h>>(x*M))&full]
        for u in units:
            v = sum(scale(row,u,M) << (M*((u*x)%M)) for x,row in rows)
            all_holes[v] = max(s,all_holes.get(v,0))
    rows = sorted(((s,h) for h,s in all_holes.items()),reverse=True)
    survivors = []
    for f,w in fs:
        tick()
        sf, k = schur(f,M), f.bit_count()
        for cap,h in rows:
            if k+7*cap<T:
                break
            if sf & h == sf:
                survivors.append((f,w,cap))
                break
    print("large-box capacity signatures; F orbits passing capacity:",
          len(rows),len(survivors),flush=True)

    # G is the box in lane 4. In Z_(2M), D=2F union (2G+1).
    # Make the slope of G equal to 1 by a unit on D, considering all
    # resulting orientations of F and all translations of G.
    lifts = {}
    def lift(m):
        if m not in lifts:
            lifts[m] = sum(1<<(2*i) for i in bits(m))
        return lifts[m]

    def odd_edges(f):
        # B3(a,a,a) and B3(a,a,2v), a=2i+1, imply forbidden G pairs.
        adj = [0]*M
        for i in range(M):
            z = (2*i+1)%M
            if not (f>>z)&1:
                continue
            js = [(3*i+1)%M]
            js.extend((i+v)%M for v in bits(f & rot(f,z,M)))
            for j in js:
                adj[i] |= 1<<j
                adj[j] |= 1<<i
        return adj

    raw, final = set(), set()
    counts = Counter()
    for f,w,cap in survivors:
        tick()
        k = f.bit_count()
        # D contains 2F, so its other mod-4 cosets already obey this bound.
        outer = 2*cap3(f,M)
        low = max(dmin,T-3*outer,emin-outer)-k
        low = max(low,T-k-6*cap)
        high = min(cap,M-(f & (full^evens)).bit_count())
        if low>high:
            continue
        counts["F orbits passing area bounds"] += 1
        ps = [p for p in base if low<=p.bit_count()<=high]
        for ff in sorted({scale(f,u,M) for u in units}):
            tick()
            sf, adj = schur(ff,M), odd_edges(ff)
            for p in ps:
                if sf & holes(p) != sf:
                    continue
                for g in {rot(p,a,M) for a in range(M)}:
                    if any(g & adj[i] for i in bits(g)):
                        continue
                    d = lift(ff) | (lift(g)<<1)
                    if not free(d,2*M):
                        continue
                    rep = min(scale(d,u,2*M) for u in range(1,2*M,2))
                    if rep in raw:
                        continue
                    raw.add(rep)
                    outer2 = cap3(d,2*M)
                    if d.bit_count()+3*outer2>=T and d.bit_count()+outer2>=emin:
                        final.add(rep)
        counts["F orbits fully scanned after area bounds"] += 1
    print("D search:",dict(counts))
    print("D unit orbits before and after final necessary bound:",len(raw),len(final))
    print("surviving D masks (first 20):",sorted(final)[:20],flush=True)

a = {1,3,4,5,7}
ordered = sum(all(v%8 in a for v in (x,y,z,x+y,x+z,y+z,x+y+z))
              for x,y,z in product(range(8),repeat=3))
print("equality control mod 8: set, size, ordered cube witnesses:",sorted(a),len(a),ordered)
for n in (512,1024):
    try:
        run(n)
    except Budget:
        print("Time guard: incomplete at N =",n,flush=True)
        break
```
