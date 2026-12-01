```python
from itertools import permutations
from functools import cache, reduce
from collections import Counter
from fractions import Fraction
from math import comb, gcd
import numpy as np

ALL = (1 << 15) - 1
def subs(m):
    u = m
    while True:
        yield u
        if not u:
            break
        u = (u - 1) & m

def pts(m):
    return tuple(i + 1 for i in range(15) if m >> i & 1)

spaces = {frozenset([0])}
for v in range(1, 16):
    spaces |= {s | frozenset(a ^ v for a in s) for s in spaces}
spaces = sorted((sum(1 << (v-1) for v in s if v) for s in spaces),
                key=lambda m: (m.bit_count(), m))
assert len(spaces) == 67
dim = {y: (y.bit_count()+1).bit_length()-1 for y in spaces}
span = [0]*32768
for y in reversed(spaces):
    for u in subs(y):
        span[u] = y
rk = [dim[y] for y in span]
xor = [0]*32768
for m in range(1, 32768):
    xor[m] = xor[m & (m-1)] ^ (m & -m).bit_length()

basis = np.asarray(list(permutations(range(1,16), 4)), dtype=np.uint16)
images = np.zeros((len(basis),16), dtype=np.uint16)
for v in range(1,16):
    images[:,v] = images[:,v & (v-1)] ^ basis[:,(v & -v).bit_length()-1]
images = images[np.all(images[:,1:] != 0, axis=1)]
ng = len(images)
assert ng == 20160
group = np.arange(ng)
def groupkeys(a):
    return sum(a[:,1<<i].astype(np.int32) << (4*i) for i in range(4))
gkey = dict(zip(groupkeys(images), range(ng)))
inv = np.array([gkey[k] for k in groupkeys(np.argsort(images, axis=1))])
def chunk(start, n):
    t = np.zeros((ng,1<<n), dtype=np.uint16)
    for m in range(1,1<<n):
        t[:,m] = t[:,m & (m-1)] | (1 << (images[:,start+(m & -m).bit_length()-1]-1))
    return t
lo, hi = chunk(1,8), chunk(9,7)
def act(g,m):
    return lo[g,m&255] | hi[g,m>>8]
def one(g,m):
    return int(act(g,m))

cq, tq = [-1]*32768, [-1]*32768
cf, tf, rel, rid, uspec, orbit = {}, {}, {}, {}, {}, {}
pairs = []
for q in range(32768):
    c = q.bit_count()-rk[q]
    if c > 4 or cq[q] >= 0:
        continue
    iq = act(group,q)
    stab = group[iq == q]
    for m,b in zip(iq.tolist(), inv.tolist()):
        cq[m], tq[m] = q,b
    cf[q] = np.full(32768,-1,dtype=np.int16)
    tf[q] = np.full(32768,-1,dtype=np.int16)
    rel[q] = sorted(u for u in subs(q) if xor[u] == 0)
    rid[q] = {m:i for i,m in enumerate(rel[q])}
    assert len(rel[q]) == 1<<c
    assert all(rel[q][i^j] == (a^b) for i,a in enumerate(rel[q]) for j,b in enumerate(rel[q]))
    uspec[q] = [(u,sum(1<<(i-1) for i,a in enumerate(rel[q]) if i and not a & ~u))
                for u in subs(q)]
    for f in reversed(list(subs(ALL^q))):
        if cf[q][f] >= 0:
            continue
        im = act(stab,f)
        cf[q][im] = f
        tf[q][im] = inv[stab]
        pairs.append((f,q))
        orbit[f,q] = ng // int(np.count_nonzero(im == f))
pairs.sort(key=lambda t:(rk[t[0]|t[1]], t[1].bit_count(), t))
Ds = [np.array([a for a in spaces if a < (1<<((1<<c)-1))], dtype=np.int32) for c in range(5)]
Dpos = [{int(m):i for i,m in enumerate(ms)} for ms in Ds]
defects = [np.array([c-dim[int(m)] for m in ms]) for c,ms in enumerate(Ds)]
offset, nr = {}, 0
for f,q in pairs:
    offset[f,q] = nr
    nr += len(Ds[q.bit_count()-rk[q]])
print("projection orbits by nullity:",
      sorted(Counter(q.bit_count()-rk[q] for f,q in pairs if rk[f|q]==4).items()),
      "DP rows including lower ranks:", nr, flush=True)

@cache
def remap(pq, childq, g1, g2):
    c = pq.bit_count()-rk[pq]
    a = np.zeros(len(Ds[c]),dtype=np.int32)
    for j,m in enumerate(rel[childq][1:]):
        p = rid[pq][one(inv[g1],one(inv[g2],m))]
        a |= ((Ds[c] >> (p-1)) & 1) << j
    tab = Dpos[childq.bit_count()-rk[childq]]
    return np.array([tab[int(m)] for m in a],dtype=np.int32)

@cache
def gauss(n,k):
    if k<0 or k>n:
        return 0
    if k==0 or k==n:
        return 1
    return gauss(n-1,k-1) + (1<<k)*gauss(n-1,k)

# Store degrees 0..4, modulo 2^64. Final coefficients are uniquely
# recoverable: Theorem 4.9 and the descent labeling bound each by
# 70 times the number of complete flags in the ambient binary space.
flagbound = 70
for i in range(1,10):
    flagbound *= (1<<i)-1
assert flagbound < (1<<63)
I = np.eye(5,dtype=np.int64)
K = [(-1)**j * sum(np.eye(5,k=h,dtype=np.int64) for h in range(min(4,j)+1)) for j in range(10)]
T = [(-1)**j * np.eye(5,k=j,dtype=np.int64) for j in range(10)]

@cache
def transfer(y,k,d,x,finish=False):
    a = np.zeros((30,5 if finish else 30),dtype=np.int64)
    for s in range(d,6):
        for w in ([5] if finish else range(s,6)):
            n = gauss(w-d,s-d) << ((w-s)*k)
            gap = w+x-s-y
            if finish:
                a[5*s:5*s+5] = n*T[gap]
            else:
                a[5*s:5*s+5,5*w:5*w+5] = n*K[gap]
    return a

@cache
def selfinv(y,k,d):
    a = transfer(y,k,d,y)
    p = np.eye(30,dtype=np.int64)
    p[:5*d,:] = 0
    n = p-a
    b = p.copy()
    for _ in range(5):
        b = p+b@n
    assert np.array_equal(b@a,p)
    return b

@cache
def charweight(f,h):
    return sum((-1)**(4-dim[z]) * (1<<comb(4-dim[z],2))
               for z in spaces if not (z&f) and not (h&~z))

pk = np.zeros((5,nr,30),dtype=np.int64)
pt = np.zeros((nr,5),dtype=np.int64)
polys, baseline, mixedpolys = set(),set(),set()
counts, changes = Counter(), Counter()
samples = []
objects = {}
for f,q in pairs:
    X = span[f|q]
    x = dim[X]
    c = q.bit_count()-rk[q]
    ds = defects[c]
    nd = len(ds)
    first = offset[f,q]
    single, multi = [], []
    for Y in spaces:
        if Y & ~X:
            continue
        fy = f&Y
        for u in subs(q&Y):
            if span[fy|u] != Y or (Y == X and u == q):
                continue
            g1, childq = tq[u], cq[u]
            f1 = one(g1,fy)
            childf = int(cf[childq][f1])
            base = offset[childf,childq]
            assert base < first
            if u.bit_count() == rk[u]:
                single.append(base)
            else:
                g2 = int(tf[childq][f1])
                multi.append(base + remap(q,childq,g1,g2))
    mm = np.stack(multi) if multi else None
    def aggregate(a):
        v = np.zeros((nd,a.shape[-1]),dtype=np.int64)
        if single:
            v += a[single].sum(axis=0)
        if mm is not None:
            v += a[mm].sum(axis=0)
        return v

    # B is the Boolean finite difference of J=K^{-1} in the visible
    # singleton set, with J set to zero for nonspanning projections.
    # Thus summing B over contained subsets recovers the flat's J.
    rhs = -aggregate(pk[x])
    if not X:
        rhs[:,0] += 1
    k = x-rk[q]
    for d in range(c+1):
        ids = np.flatnonzero(ds==d)
        b = rhs[ids] @ selfinv(x,k,d)
        for target in range(x,5):
            pk[target,first+ids] = b @ transfer(x,k,d,target)
        pt[first+ids] = b @ transfer(x,k,d,4,True)
    if x != 4:
        continue
    h = aggregate(pt) + pt[first:first+nd]

    # Independent constant-term check. Count linear maps to F_2^m
    # avoiding zero on every column. On W they must be injective.
    # Z is the kernel on X after quotienting by the image of W.
    h0 = np.zeros(nd,dtype=np.int64)
    for u,required in uspec[q]:
        a = ((-1)**u.bit_count() * charweight(f,span[u])) << (10+5*(4-rk[u]))
        h0 += a * ((Ds[c]&required)==required)
    assert np.array_equal(h[:,0],h0), (f,q,h[:,0],h0)
    assert np.all((0<h)&(h<=flagbound))
    g = h.copy()
    for i in range(5):
        for j in range(i):
            g[:,i] -= comb(8-2*j,i-j)*g[:,j]
    assert np.all(g>0)
    gg = [tuple(map(int,row)) for row in g]
    baseg = gg[int(np.flatnonzero(ds==0)[0])]
    baseline.add(baseg)
    tri = sum(1<<(i-1) for i,a in enumerate(rel[q]) if i and a.bit_count()==3)
    for i,gamma in enumerate(gg):
        D = int(Ds[c][i])
        polys.add(gamma)
        objects.setdefault(gamma,(f,q,D))
        counts[c,int(ds[i])] += 1
        if gamma != baseg:
            changes["different from own zero-defect case"] += 1
        if D&tri and tri&~D:
            changes["mixed triangles"] += 1
            mixedpolys.add(gamma)
            if not samples and f and ds[i]>0:
                samples.append((pts(f),pts(q),[pts(a) for j,a in enumerate(rel[q]) if j and D>>(j-1)&1],gamma,baseg))

print("cases by (nullity,defect):",sorted(counts.items()))
print("total",sum(counts.values()),"distinct",len(polys),"zero-defect distinct",len(baseline),
      "new distinct",len(polys-baseline),"mixed distinct",len(mixedpolys),dict(changes))
print("mixed example (F,Q,nonzero surviving relations,gamma,zero-defect gamma):",samples)
labeled = sum(orbit[f,q] for f,q in pairs if rk[f|q]==4)
independent = sum((-1)**(4-dim[y]) * (1<<comb(4-dim[y],2)) *
                  sum(1<<(y.bit_count()-q.bit_count()) for q in subs(y) if q.bit_count()-rk[q]<=4)
                  for y in spaces)
assert independent == labeled
print("labeled projections",labeled)

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    a = reduce(gcd,p,0)
    return [v//a for v in p]
def sturm(g):
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a,b]
    while b:
        r = a[:]
        while r and len(r)>=len(b):
            gap = len(r)-len(b)
            lc = r[-1] if b[-1]>0 else -r[-1]
            r = [abs(b[-1])*v for v in r]
            for i,v in enumerate(b):
                r[gap+i] -= lc*v
            r = primitive(r)
        if not r:
            break
        a,b = b,[-v for v in r]
        seq.append(b)
    def variations(vals):
        v = [i>0 for i in vals if i]
        return sum(a!=b for a,b in zip(v,v[1:]))
    return (len(g)-len(seq[-1]),
            variations([(-1)**(len(p)-1)*p[-1] for p in seq]),
            variations([p[0] for p in seq]),variations([p[-1] for p in seq]))
st = Counter()
for g in polys:
    s = sturm(g)
    st[s] += 1
    if s[1]-s[2] != s[0]:
        f,q,D = objects[g]
        print("SUSPECT F,Q,D,gamma,Sturm",pts(f),pts(q),
              [pts(a) for j,a in enumerate(rel[q]) if j and D>>(j-1)&1],g,s,flush=True)
print("distinct-polynomial Sturm (square-free degree,V(-inf),V(0),V(+inf)):",dict(st),flush=True)

def margin(g,t):
    n,d = t.numerator,t.denominator
    a,b,c,e,f = g
    return (((f*n+e*d)*n+c*d*d)*n+b*d**3)*n+a*d**4
pool = {Fraction(-n,1<<j) for n in range(1,33) for j in range(9)}
pool.update(Fraction(-n,3) for n in range(1,16))
pool.update(Fraction(-n,5) for n in range(1,16))
grid = sorted(pool,key=lambda t:(abs(t.numerator)+t.denominator,t))
G = sorted(polys)
common = {}
for t in grid:
    s = 1 if margin(G[0],t)>0 else -1
    if all(s*margin(g,t)>0 for g in G):
        common[t] = s
trip = next(((a,b,c) for a in grid if common.get(a)==-1
             for b in grid if a<b and common.get(b)==1
             for c in grid if b<c and common.get(c)==-1),None)
print("common cuts:",trip)
if trip:
    print("minimum signed cleared margins (lc,three cuts,constant):",
          (min(g[-1] for g in G),*(min(common[t]*margin(g,t) for g in G) for t in trip),
           min(g[0] for g in G)))
```
