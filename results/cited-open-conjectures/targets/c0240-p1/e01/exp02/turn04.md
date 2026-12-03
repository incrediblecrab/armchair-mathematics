```python
from itertools import combinations
from math import gcd
from random import Random
from time import monotonic

# Test an infinite asymmetric subfamily: n=7q, selected shifts in
# {jq, jq+1 : 0<=j<7}. Compress to the residue layers containing endpoints.
rng = Random(730421)
start = monotonic()
deadline = start + 255

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def rot(x, t, n):
    return ((x << t) | (x >> (n-t))) & ((1 << n)-1)

def rank(xs):
    piv = {}
    for x in xs:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)

def verify(n, D, cols, T=None):
    d = D.bit_count()
    assert len(cols) == n and all(0 <= a < 1 << d for a in cols)
    assert all(rank(cols[i] for i in bits(rot(D,t,n))) == d
               for t in (range(n) if T is None else T))

def dual(n, Q, cols):
    fixed = list(bits(Q))
    out = [0]*n
    for j,i in enumerate(bits(((1 << n)-1) ^ Q)):
        out[i] = 1 << j
        for b in bits(cols[i]):
            out[fixed[b]] |= 1 << j
    return out

def basis_cert(n,D,tries=80):
    full = (1 << n)-1
    Q = D if 2*D.bit_count() <= n else full ^ D
    fixed = list(bits(Q))
    rest = list(bits(full ^ Q))
    d = len(fixed)
    shifts = sorted({rot(Q,t,n) for t in range(n)})
    inc = [[j for j,s in enumerate(shifts) if s >> i & 1] for i in range(n)]
    ini = [[1 << k for k,i in enumerate(fixed) if not s >> i & 1] for s in shifts]
    for trial in range(1,tries+1):
        normals = ini.copy()
        cols = [0]*n
        for j,i in enumerate(fixed):
            cols[i] = 1 << j
        rng.shuffle(rest)
        for i in rest:
            groups = sorted((normals[j] for j in inc[i]),key=len)
            # If a partial basis has codimension 1, its unique normal h
            # imposes h.x=1. Solve these equations before sampling x.
            eq = {}
            consistent = True
            for g in groups:
                if len(g) != 1:
                    break
                a = (g[0] << 1) | 1
                while a > 1 and a.bit_length() in eq:
                    a ^= eq[a.bit_length()]
                if a == 1:
                    consistent = False
                    break
                if a:
                    eq[a.bit_length()] = a
            if not consistent:
                break
            equations = sorted(eq.values(), key=int.bit_length)
            for _ in range(25):
                z = (rng.getrandbits(d) << 1) | 1
                for a in equations:
                    if (a & z).bit_count() & 1:
                        z ^= 1 << (a.bit_length()-1)
                x = z >> 1
                if all(any((h & x).bit_count() & 1 for h in g) for g in groups):
                    break
            else:
                break
            cols[i] = x
            for j in inc[i]:
                g = normals[j]
                h = next(v for v in g if (v & x).bit_count() & 1)
                normals[j] = [v ^ h if (v & x).bit_count() & 1 else v for v in g if v != h]
        else:
            verify(n,Q,cols)
            if Q != D:
                cols = dual(n,Q,cols)
                verify(n,D,cols)
            return cols,trial
    return None,tries

def cores(q):
    n = 7*q
    for r in (1,2,3):
        if 2*r < q:
            continue
        for ends in combinations(range(1,n),2*r-1):
            e = (0,) + ends + (n,)
            if len({a % q for a in e[:-1]}) != q:
                continue
            sizes = tuple(b-a for a,b in zip(e,e[1:]))
            if any(sizes[2*i:]+sizes[:2*i] < sizes for i in range(1,r)):
                continue
            yield sum(((1 << sizes[2*i])-1) << e[2*i] for i in range(r))

def orbit(n,D,todo):
    full = (1 << n)-1
    found = set()
    for u in range(1,n):
        if gcd(n,u) != 1:
            continue
        y = sum(1 << ((u*i)%n) for i in bits(D))
        for t in range(n):
            z = rot(y,t,n)
            if z in todo:
                found.add(z)
            if (z ^ full) in todo:
                found.add(z ^ full)
    return found

# A clean layer r contains no step x-1 -> x at which D changes.
# On it the restrictions of D+jq and D+jq+1 agree and are cyclic
# translates of one seven-point shape. On the retained layers, +1
# acts as the successor after compression, since D is constant through
# each deleted stretch. The direct sum of the layer and core colorings
# therefore uses exactly |D| bits. Validate the actual assembled matrix.
def lift(q,D):
    n = 7*q
    hot = sorted({i % q for i in bits(D ^ rot(D,1,n))})
    assert len(hot) <= 6
    cols = [0]*n
    dim = 0
    pieces = [[a*q+r for a in range(7) for r in hot]] if hot else []
    pieces += [[a*q+r for a in range(7)] for r in range(q) if r not in hot]
    for positions in pieces:
        local = sum(((D >> p) & 1) << i for i,p in enumerate(positions))
        cert,_ = basis_cert(len(positions),local)
        assert cert is not None
        for i,p in enumerate(positions):
            cols[p] = cert[i] << dim
        dim += local.bit_count()
    assert dim == D.bit_count()
    T = sorted({(j*q+e)%n for j in range(7) for e in (0,1)})
    verify(n,D,cols,T)
    return len(hot), len(T)

nchecks = 0
for q in (7,11,19,37):
    n = 7*q
    for r in (1,2,3):
        for _ in range(20):
            e = sorted(rng.sample(range(n),2*r))
            D = sum(((1 << (b-a))-1) << a for a,b in zip(e[::2],e[1::2]))
            D = rot(D,rng.randrange(n),n)
            lift(q,D)
            nchecks += 1
print("independent assembled full-column rank checks",nchecks,flush=True)

for m in range(128):
    c,_ = basis_cert(7,m)
    assert c is not None
print("all 128 individual layer shapes certified",flush=True)

for q in (6,5,4,3,2,1):
    n = 7*q
    raw = list(cores(q))
    todo = set(raw)
    assert len(todo) == len(raw)
    solved = classes = hardest = 0
    failures = []
    example = None
    for D in raw:
        if monotonic() > deadline:
            break
        if D not in todo:
            continue
        equivalent = orbit(n,D,todo)
        todo -= equivalent
        classes += 1
        cols,trial = basis_cert(n,D)
        if cols is None:
            failures.append((D,len(equivalent)))
            continue
        solved += len(equivalent)
        if trial > hardest:
            hardest = trial
            example = (D,cols)
    print("q",q,"n",n,"cyclic core shapes",len(raw),"certified",solved,
          "affine/complement classes processed",classes,"failed",failures[:10],
          "not processed",len(todo),"hardest trial count",hardest,
          "seconds",round(monotonic()-start,1),flush=True)
    if q == 6:
        print("42-point example (D bitset, binary columns)",example,flush=True)
    if monotonic() > deadline:
        break
```
