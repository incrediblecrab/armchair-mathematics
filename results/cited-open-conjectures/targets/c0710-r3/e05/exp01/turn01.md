```python
from pathlib import Path
from tempfile import mkdtemp

src = r'''
from itertools import combinations
from functools import lru_cache, reduce
from operator import xor
from math import prod, gcd
from sympy import factorint

S = (0,1,11,13,20,29,30,37,45,48,51,52,56)
T0 = (0,1,11,13,30,45)

def insert(B, x):
    while x:
        k = x.bit_length()-1
        if k not in B:
            B[k] = x
            return
        x ^= B[k]

@lru_cache(None)
def primes(n):
    return tuple(map(int, factorint(abs(n))))

def places(T):
    return (-1, *sorted({2}.union(*(primes(b-a) for a,b in combinations(T,2)))))

def model(T):
    # x=L/(t+T[0]), Y=L^2*y/(t+T[0])^3 gives a monic quintic.
    ds = [j-T[0] for j in T[1:]]
    L = prod(ds)
    E = [-L//d for d in ds]
    c = prod(int(p)**(int(v)//2) for p,v in factorint(gcd(*E)).items())
    E = tuple(e//(c*c) for e in E)
    assert L**2 % c**5 == 0 and prod(-e for e in E) == (L**2//c**5)**2
    return E, L**2//c**5

def torsion(E, e):
    return tuple(e-z if z != e else prod(e-w for w in E if w != e) for z in E)

def descent(T):
    E, Y0 = model(T)
    G = places(T)
    ng = len(G)
    constraints = {}
    local_dims = []
    for p in G:
        bits = 1 if p == -1 else 3 if p == 2 else 2
        target = 2 if p == -1 else 6 if p == 2 else 4
        mask = (1<<bits)-1
        nonsq = set() if p < 3 else set(range(1,p)) - {i*i%p for i in range(1,p)}
        @lru_cache(None)
        def sc(n):
            assert n
            if p == -1:
                return int(n < 0)
            v = 0
            while n%p == 0:
                v ^= 1
                n //= p
            if p == 2:
                u = n%8
                return v | (int(u in (3,7))<<1) | (int(u in (3,5))<<2)
            return v | (int(n%p in nonsq)<<1)
        def pairing(a,b):
            if p == -1:
                return a&b
            v,w = a&1,b&1
            if p == 2:
                return (((a>>1)&1)*((b>>1)&1)) ^ (v*(b>>2)) ^ (w*(a>>2))
            return (v*(b>>1)) ^ (w*(a>>1)) ^ (v*w*int(p%4 == 3))
        loc = {}
        def add(vals):
            if reduce(xor, vals) == 0:
                insert(loc, sum(v<<(bits*i) for i,v in enumerate(vals)))
        for e in E:
            add(tuple(sc(n) for n in torsion(E,e)))
        add(tuple(sc(-e) for e in E))   # the original positive infinity
        def tryx(num,den):
            vals = [num-e*den for e in E]
            if 0 not in vals:
                d = sc(den)
                add(tuple(sc(n)^d for n in vals))
        if p > 0 and len(loc) < target:
            def vp(n):
                k = 0
                while n%p == 0:
                    k += 1
                    n //= p
                return k
            depth = max(vp(b-a) for a,b in combinations(E,2))+4
            units = (1,3,5,7) if p == 2 else range(1,p)
            for k in range(-3,depth+1):
                den,step = p**max(0,-k),p**max(0,k)
                for e in E:
                    for u in units:
                        tryx(e*den+u*step,den)
                    if len(loc) == target:
                        break
                if len(loc) == target:
                    break
        assert len(loc) <= target, (p,loc)
        local_dims.append((p,len(loc),target))
        # Local Kummer images are self-orthogonal for the sum of the five
        # Hilbert symbols. A missing local generator weakens only the bound.
        for h in loc.values():
            hc = [(h>>(i*bits))&mask for i in range(5)]
            row = 0
            for i in range(4):
                for j,g in enumerate(G):
                    row |= pairing(sc(g),hc[i]^hc[4]) << (i*ng+j)
            insert(constraints,row)
        sc.cache_clear()
    # Entire global ambient space: four independent S-unit squareclasses;
    # the fifth is their product. Outside G the model has good odd reduction.
    def glob(n):
        v = int(n<0)
        n = abs(n)
        for j,p in enumerate(G[1:],1):
            while n%p == 0:
                v ^= 1<<j
                n //= p
        assert n == 1
        return v
    known = {}
    for V in [torsion(E,e) for e in E] + [tuple(-e for e in E)]:
        h = sum(glob(n)<<(i*ng) for i,n in enumerate(V[:4]))
        assert all((h&r).bit_count()%2 == 0 for r in constraints.values())
        insert(known,h)
    dim = 4*ng-len(constraints)
    return dict(E=E,Y0=Y0,local=local_dims,rows=len(constraints),
                selmer_dim_upper=dim,rank_upper=dim-4,
                rank_lower=max(0,len(known)-4))
'''
work = Path(mkdtemp(prefix="rudin_g2_"))
(work/"descent.py").write_text(src)
exec(compile(src, str(work/"descent.py"), "exec"))
print("Reusable module:", work/"descent.py")
print("S residue counts:", [(p,len({i%p for i in S})) for p in (7,11,13)])
print("Primary T residues mod 7:", [i%7 for i in T0])
r = descent(T0)
print("Primary:", T0, r, flush=True)

if r["rank_upper"] > 1:
    from collections import Counter
    trials = [(T,tuple(p for p in (7,11,13) if len({i%p for i in T})==6))
              for T in combinations(S,6) if T != T0]
    trials = [(T,ps) for T,ps in trials if ps]
    trials.sort(key=lambda z:(len(places(z[0])), max(places(z[0])),
                              z[0][-1]-z[0][0], z[0]))
    hist = Counter()
    found = 0
    for T,ps in trials:
        rr = descent(T)
        hist[rr["rank_upper"]] += 1
        if rr["rank_upper"] <= 1:
            print("Chabauty candidate:", T, "good forced primes:", ps, rr, flush=True)
            found += 1
            if found == 5:
                break
    print("Alternative rank-upper histogram (tested only):", sorted(hist.items()))
```
