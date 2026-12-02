```python
from collections import Counter
from itertools import accumulate
from math import comb, gcd
import numpy as np
import sympy as sp

# Exhaust ALL supports of distinct nonzero columns in F_2^5, including
# nonspanning supports. Use GL(5,2) orbits, with labelled subset counts.
def group4():
    gens = []
    for i in range(3):
        gens.append(tuple(x ^ (((x>>i ^ x>>(i+1)) & 1)*(3<<i))
                          for x in range(16)))
    gens.append(tuple(x ^ ((x&1)<<1) for x in range(16)))
    ident = tuple(range(16))
    elts, seen = [ident], {ident}
    for p in elts:
        for g in gens:
            z = tuple(g[x] for x in p)
            if z not in seen:
                seen.add(z)
                elts.append(z)
    assert len(elts) == 20160
    return np.array(elts, dtype=np.int16)

gp = group4()
ng = len(gp)
basis = [1,2,4,8]
powers = np.array([1,16,256,4096], dtype=np.int32)
lookup = np.full(65536,-1,dtype=np.int32)
lookup[gp[:,basis] @ powers] = np.arange(ng)
inv = lookup[np.argsort(gp,axis=1)[:,basis] @ powers]
assert min(inv) >= 0
imbit = np.left_shift(np.uint32(1),gp.astype(np.uint32)).astype(np.uint16)

def chunk(start,n):
    out = np.zeros((1<<n,ng),dtype=np.uint16)
    for j in range(n):
        k = 1<<j
        out[k:2*k] = out[:k] | (imbit[:,start+j]>>1)
    return out

lo,hi = chunk(1,8),chunk(9,7)
translate = np.zeros((16,65536),dtype=np.uint16)
for v in range(16):
    k = 1<<v
    bit = (np.uint32(1)<<(np.arange(16,dtype=np.uint32)^v)).astype(np.uint16)
    translate[:,k:2*k] = translate[:,:k] | bit[:,None]

# Fix a hyperplane. Its stabilizer acts as AGL(4,2) on the 16 points
# outside it and by the corresponding linear part on the 15 inside it.
tid = np.full(65536,-1,dtype=np.int16)
back = np.full(65536,-1,dtype=np.int32)
tables, packed, parsize = [], [], []
for t in range(65536):
    if tid[t] != -1:
        continue
    orbit = len(tables)
    gt = np.zeros(ng,dtype=np.uint16)
    for v in range(16):
        if t>>v & 1:
            gt |= imbit[:,v]
    for j in range(16):
        images = translate[j,gt]
        tid[images] = orbit
        back[images] = inv
    nt = int(np.count_nonzero(tid==orbit))
    stab = np.flatnonzero(np.isin(gt,translate[:,t]))
    si = np.full(32768,-1,dtype=np.int32)
    for s in range(32768):
        if si[s] != -1:
            continue
        images = np.unique(lo[s&255,stab] | hi[s>>8,stab])
        si[images] = len(packed)
        packed.append((t<<15)|s)
        parsize.append(nt*len(images))
    tables.append(si)
assert sum(parsize)==2**31
tables = np.array(tables)
raw = np.array(packed,dtype=np.uint32)

def par(x):
    t = x>>15
    a = back[t]
    s = lo[x&255,a] | hi[(x>>8)&127,a]
    return tables[tid[t],s]

# A left coset of the hyperplane stabilizer is specified by the
# nonzero functional that becomes the last coordinate. Thus 31 images
# suffice to merge the parabolic orbits into full GL(5,2) orbits.
best = np.arange(len(raw),dtype=np.int32)
for u in range(1,32):
    pivot = (u&-u).bit_length()-1
    below = (1<<pivot)-1
    y = np.zeros_like(raw)
    for v in range(1,32):
        low = (v&below) | ((v>>(pivot+1))<<pivot)
        image = low | (((u&v).bit_count()%2)<<4)
        y |= ((raw>>(v-1))&1)<<(image-1)
    best = np.minimum(best,par(y))
assert np.array_equal(best[best],best)
ids = sorted(set(map(int,best)), key=lambda a:(int(raw[a]).bit_count(),int(raw[a])))
nid = np.full(len(raw),-1,dtype=np.int32)
nid[ids] = np.arange(len(ids))
fid = nid[best]
reps = list(map(int,raw[ids]))
m = len(reps)
weight = np.zeros(m,dtype=np.int64)
np.add.at(weight,fid,parsize)
assert all(9999360%int(w)==0 for w in weight)
print("Affine outside-support orbits, parabolic pair orbits, full GL orbits:",
      len(tables),len(raw),m,flush=True)

def rank(x):
    piv = [0]*5
    while x:
        bit = x&-x
        x -= bit
        v = bit.bit_length()
        while v:
            j = v.bit_length()-1
            if not piv[j]:
                piv[j] = v
                break
            v ^= piv[j]
    return sum(bool(v) for v in piv)

sizes = np.array([x.bit_count() for x in reps],dtype=np.int16)
ranks = np.array([rank(x) for x in reps],dtype=np.int16)
nulls = list(map(int,sizes-ranks))
assert all(sum(map(int,weight[sizes==n]))==comb(31,n) for n in range(32))
first = {n:int(np.flatnonzero(sizes==n)[0]) for n in range(32)}

# D[b,a] counts labelled subsets of representative b having type a.
# Summing deletions counts each such subset exactly |b|-|a| times.
D = np.zeros((m,m),dtype=np.int64)
cyclic = []
for i,x in enumerate(reps):
    n = x.bit_count()
    es = [v for v in range(31) if x>>v & 1]
    children = Counter(int(fid[par(x^(1<<v))]) for v in es)
    cyclic.append(all(ranks[j]==ranks[i] for j in children))
    k = first[n]
    if k:
        num = sum(w*D[j,:k] for j,w in children.items())
        den = n-sizes[:k]
        assert not np.any(num%den)
        D[i,:k] = num//den
    D[i,i] = 1
    assert D[i].sum() == 1<<n

def prim(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = gcd(*p)
    return [v//d for v in p]

def sturm(g):
    a = prim(list(g))
    seq = [a]
    if len(a)>1:
        seq.append(prim([i*a[i] for i in range(1,len(a))]))
    while len(seq[-1])>1:
        a,b = seq[-2][:],seq[-1]
        while len(a)>=len(b):
            shift = len(a)-len(b)
            c = a[-1] if b[-1]>0 else -a[-1]
            a = [abs(b[-1])*v for v in a]
            for j,v in enumerate(b):
                a[shift+j] -= c*v
            a = prim(a)
        if not a:
            t = sp.Symbol("t")
            sq = sp.Poly.from_list(list(reversed(g)),t,domain=sp.ZZ).sqf_part()
            return sturm(tuple(map(int,reversed(sq.all_coeffs()))))
        seq.append([-v for v in a])
    def variations(xs):
        s = [v>0 for v in xs if v]
        return sum(v!=w for v,w in zip(s,s[1:]))
    return len(seq[0])-1,variations((-1)**(len(p)-1)*p[-1] for p in seq),variations(p[0] for p in seq)

wordmasks = [sum(1<<(v-1) for v in range(1,32) if (u&v).bit_count()%2)
             for u in range(1,32)]
H = [None]*m
H[0] = (1,)
stats,short,cache = Counter(),Counter(),{}
for i in range(1,m):
    if not cyclic[i]:
        continue
    x,r = reps[i],nulls[i]
    # Accumulate (1-x)H in ordinary, unpacked integer coefficients.
    diff = [0]*(r+2)
    diff[r],diff[r+1] = (-1)**r,(-1)**(r+1)
    mob = 0
    for j0 in np.flatnonzero(D[i]):
        j = int(j0)
        c = int(D[i,j])
        if ranks[j]==sizes[j]:
            mob += c*(-1)**int(ranks[i]-ranks[j])
        if j==i or not cyclic[j]:
            continue
        k = r-nulls[j]
        assert k>0
        mul = c if k%2 else -c
        for a,v in enumerate(H[j]):
            z = mul*v
            diff[a] += z
            diff[a+k+1] -= z
    hh = tuple(accumulate(diff))
    assert hh[-2:]==(0,0)
    h = H[i] = hh[:r]
    assert h==h[::-1] and h[0]==mob>0
    g = []
    for j in range((r-1)//2+1):
        g.append(h[j]-sum(v*comb(r-1-2*a,j-a) for a,v in enumerate(g)))
    assert min(g)>=0
    while not g[-1]:
        g.pop()
    g = tuple(g)
    key = (r,g)
    if key not in cache:
        cache[key] = sturm(g)
    d,vm,v0 = cache[key]
    if vm-v0!=d:
        print("DEFICIT: multiplicity one on columns",
              [j+1 for j in range(31) if x>>j&1],
              "nullity",r,"gamma ascending",g,"Sturm",(d,vm,v0),flush=True)
        break
    stats[(int(ranks[i]),r,len(g)-1,d,vm,v0)] += 1
    if ranks[i]==5 and r>=9:
        words = [w&x for w in wordmasks]
        circuits = [w for w in words if 3<=w.bit_count()<=4
                    and not any(z!=w and z&w==z for z in words)]
        if any(v&w for a,v in enumerate(circuits) for w in circuits[:a]):
            short[r] += 1
    if x in ((1<<15)-1,(1<<31)-1) or (ranks[i]==4 and r==11):
        print("Full geometry: corank",int(ranks[i]),"rank",r,
              "gamma ascending",g,"Sturm",(d,vm,v0),flush=True)
else:
    print("Nonempty cyclic support orbits tested:",sum(stats.values()),
          "distinct (rank,gamma):",len(cache))
    print("Degree or endpoint variations different from "
          "(floor((r-1)/2),floor((r-1)/2),floor((r-1)/2),0):",
          [(k,n) for k,n in stats.items() if k[2:]!=((k[1]-1)//2,)*3+(0,)])
    print("Corank 5: (dual rank, cyclic support orbits, labelled cyclic supports,"
          " orbits with intersecting circuits of sizes 3 or 4)")
    for r in range(1,27):
        I = [i for i in range(m) if ranks[i]==5 and nulls[i]==r and cyclic[i]]
        if I:
            print((r,len(I),sum(int(weight[i]) for i in I),short[r] if r>=9 else None))
```
