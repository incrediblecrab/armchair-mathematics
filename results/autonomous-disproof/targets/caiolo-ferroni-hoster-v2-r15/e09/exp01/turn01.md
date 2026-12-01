```python
from pathlib import Path
import tempfile, runpy

work = Path(tempfile.mkdtemp(prefix="dual_chow_masks_", dir=".")).resolve()
print("Work directory:", work, flush=True)
source = r'''
from collections import Counter
from functools import cache, lru_cache
from itertools import product
from math import comb, gcd
from pathlib import Path
import json, time

HERE = Path(__file__).resolve().parent
BITS = 128
X = 1 << BITS
GEOM = [(X**(i+1)-1)//(X-1) for i in range(14)]

def coordinates(basis):
    pts = [0]
    for v in basis:
        pts += [p ^ v for p in pts]
    return pts

def basis_of(points):
    piv = {}
    for y in points:
        while y and y.bit_length() in piv:
            y ^= piv[y.bit_length()]
        if y:
            piv[y.bit_length()] = y
    return list(piv.values())

CAN, ORBITS, QHYP, PAR = {}, {}, {}, {}
for a in range(4):
    n = 1 << a
    maps = []
    for bas in product(range(1,n), repeat=a):
        perm = coordinates(bas)
        if len(set(perm)) == n:
            maps.append([sum(1 << perm[q] for q in range(n) if m >> q & 1)
                         for m in range(1 << n)])
    canon, orbits = {}, {}
    for B in range(1 << n):
        for C in range(1 << n):
            if (B,C) in canon:
                continue
            orbit = {(g[B],g[C]) for g in maps}
            orbits[B,C] = len(orbit)
            canon.update(dict.fromkeys(orbit,(B,C)))
    CAN[a], ORBITS[a] = canon, orbits
    PAR[a] = [sum(1 << q for q in range(n) if (b&q).bit_count()%2)
              for b in range(n)]
    QHYP[a] = []
    for b in range(1,n):
        pts = coordinates(basis_of(q for q in range(n) if not (b&q).bit_count()%2))
        QHYP[a].append([sum(1 << i for i,q in enumerate(pts) if m >> q & 1)
                        for m in range(1 << n)])

# Ambient coordinates (u,q,z) have dimensions (h,a,j). Over (q,z)
# the entire u-fiber is retained according to B if z=e, C otherwise.
# There are also thin points at u=q=0: the distinguished nonzero e
# if w=1, and t independent other basis directions.
@cache
def norm(a,j,B,C,e,w,t):
    if not j:
        assert not (e or w or t)
        C = B
    if B & 1:
        w = 0
    if C & 1:
        t = 0
    if B == C and e:
        e,w,t = 0,0,t+w
    assert w <= e and t+e <= j
    B,C = CAN[a][B,C]
    return a,j,B,C,e,w,t

@cache
def info(s):
    a,j,B,C,e,w,t = s
    thin = ([1] if w else []) + [1 << (i+e) for i in range(t)]
    full = [(q << j) | z for q in range(1 << a) for z in range(1 << j)
            if ((B if z == e else C) >> q) & 1]
    return len(full), int(0 in full), len(basis_of(full+thin)), w+t

def size_rank(h,s):
    f,zero,p,t = info(s)
    return (f << h)-zero+t, p+(h if f else 0)

@cache
def transition(s):
    a,j,B,C,e,w,t = s
    base, lift = Counter(), Counter()
    for restrict in QHYP[a]:
        base[norm(a-1,j,restrict[B],restrict[C],e,w,t)] += 1
    for d in range(1 << j):
        de = int(bool(d & e))
        kept = t - ((d >> e) & ((1 << t)-1)).bit_count()
        lift[norm(a,j,B,C,e,w*(1-de),kept)] += 1 << a
        if d:
            for ones in PAR[a]:
                keep = ones if de else ~ones
                newB = (B & keep) | (C & ~keep)
                base[norm(a,j-1,newB,C,e*(1-de),w*(1-de),kept)] += 1
    assert sum(base.values()) == (1 << (a+j))-1
    assert sum(lift.values()) == 1 << (a+j)
    return tuple(base.items()),tuple(lift.items())

def hyperplanes(h,s):
    base,lift = transition(s)
    for v,k in base:
        yield h,v,k
    if h:
        for v,k in lift:
            yield h-1,v,k*((1 << h)-1)

def finish(v,p):
    return tuple(v) + (sum((1 if (p-i)%2 else -1)*GEOM[p-i]*z
                           for i,z in enumerate(v)),)

@cache
def gaussian(n,i):
    if i == 0 or i == n:
        return 1
    return gaussian(n-1,i-1)+(gaussian(n-1,i) << i)

@cache
def standard(p,pg):
    if not p:
        return (1,)
    return finish([(gaussian(p,i) if pg else comb(p,i))*standard(i,pg)[i]
                   for i in range(p)],p)

# The i-th entry sums F*_{0,U}(X) over the column-spanned i-spaces.
# Each such U lies in exactly 2^(n-i)-1 ambient hyperplanes.
@lru_cache(maxsize=45000)
def sums(h,s):
    a,j,*_ = s
    n = h+a+j
    m,p = size_rank(h,s)
    if m == p:
        return standard(p,False)
    if m == (1 << p)-1:
        return standard(p,True)
    if p < n:
        for k,v,_ in hyperplanes(h,s):
            if size_rank(k,v)[0] == m:
                return sums(k,v)
        raise AssertionError(("missing containing hyperplane",h,s,m,p))
    v = [0]*p
    for k,sub,mult in hyperplanes(h,s):
        for i,z in enumerate(sums(k,sub)):
            v[i] += mult*z
    for i in range(p):
        v[i],rem = divmod(v[i],(1 << (p-i))-1)
        assert not rem, (h,s,i)
    return finish(v,p)

def polynomial(h,s):
    v = sums(h,s)
    p = len(v)-1
    assert p == size_rank(h,s)[1]
    enc = sum(((-1)**(p-i)*z) << (BITS*(p-i)) for i,z in enumerate(v))
    H = []
    while enc > 0:
        H.append(enc % X)
        enc //= X
    assert enc == 0 and len(H) == p and H == H[::-1]
    # Theorem 4.9 bounds every H coefficient by 2^p times the number
    # of complete ambient flags, < 2^(p+p(p+1)/2) < X for p <= 13.
    g = []
    for i in range((p-1)//2+1):
        g.append(H[i]-sum(b*comb(p-1-2*k,i-k) for k,b in enumerate(g)))
    assert all(z >= 0 for z in g) and g[0] > 0
    while g[-1] == 0:
        g.pop()
    return p,g

def primitive(f):
    content = gcd(*f)
    return [v//content for v in f]

def sturm(f):
    seq = [primitive(f)]
    if len(f) == 1:
        return seq
    seq.append(primitive([i*f[i] for i in range(1,len(f))]))
    while len(seq[-1]) > 1:
        v,b = seq[-2][:],seq[-1]
        while len(v) >= len(b):
            shift = len(v)-len(b)
            c = v[-1] if b[-1] > 0 else -v[-1]
            v = [z*abs(b[-1]) for z in v]
            for i,z in enumerate(b):
                v[i+shift] -= c*z
            while v and not v[-1]:
                v.pop()
            if v:
                v = primitive(v)
        if not v:
            break
        seq.append([-z for z in v])
    return seq

def sign(v):
    return (v>0)-(v<0)

def var(signs):
    s = [i for i in signs if i]
    return sum(i!=j for i,j in zip(s,s[1:]))

def atcut(f):
    return sum(z*(-13)**i * 128**(len(f)-1-i) for i,z in enumerate(f))

def screen(g):
    seq = sturm(g)
    if len(seq[-1]) > 1:
        import sympy as sp
        t = sp.Symbol('t')
        sf = sp.Poly.from_list(g[::-1],t,domain=sp.ZZ).sqf_part()
        seq = sturm(list(map(int,sf.all_coeffs()[::-1])))
    d = len(seq[0])-1
    vm = var([sign(f[-1])*(-1)**(len(f)-1) for f in seq])
    vz = var([sign(f[0]) for f in seq])
    vp = var([sign(f[-1]) for f in seq])
    below = None if not atcut(seq[0]) else vm-var([sign(atcut(f)) for f in seq])
    return d,vm,vz,vp,below

def run(seconds=225):
    start = time.monotonic()
    path = HERE/'rows.jsonl'
    old = [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []
    done = {(z[0],z[1],z[2]) for z in old}
    reps = ORBITS[3]
    assert sum(reps.values()) == 65536
    print("Ordered mask-pair orbits:",len(reps),flush=True)
    with path.open('a', buffering=1) as out:
        for r in (9,11,13):
            for (B,C),weight in reps.items():
                if (r,B,C) in done:
                    continue
                s = norm(3,4,B,C,1,1,3)
                p,g = polynomial(r-7,s)
                d,vm,vz,vp,below = screen(g)
                row = [r,B,C,weight,p,g,d,vm,vz,vp,below]
                out.write(json.dumps(row)+'\n')
                old.append(row)
                if vm-vp != d or vz-vp:
                    print("CANDIDATE",row,flush=True)
                    return
                if time.monotonic()-start > seconds:
                    print("Checkpoint",len(old),"last",row,"cache",sums.cache_info(),flush=True)
                    return
            rows = [z for z in old if z[0]==r]
            counts,cut,comp = Counter(),Counter(),Counter()
            for _,b,c,w,p,g,d,vm,vz,vp,l in rows:
                counts[p,d,vm,vz,vp] += w
                if p == r:
                    cut[l] += w
                if b ^ c == 255:
                    comp[l] += w
            print("Ambient",r,"rows",len(rows),"distinct gamma",len({tuple(z[5]) for z in rows}),
                  "weighted (rank,sqf,V-,V0,V+)",sorted(counts.items()),
                  "full-rank cut",dict(cut),"complementary cut",dict(comp),flush=True)
            sample = CAN[3][0x16,0x32]
            print("Overlap-and-hole sample",next(z for z in rows if tuple(z[1:3])==sample),
                  "elapsed",round(time.monotonic()-start,1),flush=True)
    print("COMPLETE",len(old),flush=True)
'''
module = work / "experiment.py"
module.write_text(source)
runpy.run_path(str(module))["run"]()
```
