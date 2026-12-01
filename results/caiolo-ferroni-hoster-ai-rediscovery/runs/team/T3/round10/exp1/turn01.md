```python
from fractions import Fraction as Q
from itertools import product, combinations
from collections import Counter, defaultdict
from math import comb
import numpy as np

D = (Q(1), Q(3, 2), Q(2))
balances = Counter(-b/(a*c) for a,b,c in product(D, repeat=3))
zs = [Q(1)] + sorted(balances)
print("balanced direction triples by z:", {str(z): balances[z] for z in zs}, flush=True)

def dimensions(z):
    vec = []
    for side in range(3):
        for s in D:
            q = z*s if side == 2 else s
            a,b = q.denominator, q.numerator
            vec.append(((a,b,0), (a,0,b), (0,a,b))[side])
    def det(v,w,t):
        a,b,c = v
        d,e,f = w
        g,h,i = t
        return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)
    independent = [(1<<i)|(1<<j)|(1<<k) for i,j,k in combinations(range(9),3)
                   if det(vec[i],vec[j],vec[k])]
    return np.array([3 if any((m&I)==I for I in independent)
                     else min(2, m.bit_count()) for m in range(512)], dtype=np.uint8)

dims = {z: dimensions(z) for z in zs}
N = 1 << 18
masks = np.arange(N, dtype=np.int32)
digits = [(masks >> (3*i)) & 7 for i in range(6)]
occ = sum((d != 0).astype(np.uint8) for d in digits)
parity = np.array([(-1)**i.bit_count() for i in range(N)], dtype=np.int8)
subs = [np.array([j for j in range(i+1) if j&i == j], dtype=np.int32)
        for i in range(512)]

def profile_data(profile):
    key = np.zeros(N, dtype=np.int64)
    dirs = np.zeros(N, dtype=np.int16)
    for d,side in zip(digits, np.repeat(np.arange(3), profile).tolist()):
        # Single-column rows are coloops in the restriction. Other rows
        # can be permuted within each side and selected-column pattern.
        K = [0,1,1,0,1,0,0,0]
        for j,pattern in enumerate([3,5,6,7]):
            K[pattern] = 1 << (3*(1+4*side+j))
        key += np.array(K, dtype=np.int64)[d]
        dirs |= (np.array([0,0,0,1,0,2,4,7], dtype=np.int16)[d] << (3*side))
    return key,dirs

def flag_gamma(rank,key):
    flat = np.ones(N, dtype=bool)
    for j in range(18):
        w = 1<<j
        r = rank.reshape(-1,2*w)
        flat.reshape(-1,2*w)[:,:w] &= r[:,:w] < r[:,w:]
    flats = np.flatnonzero(flat)
    _,first,inv = np.unique(key[flats],return_index=True,return_inverse=True)
    rep = flats[first]
    R = rank[rep]
    assert np.array_equal(R[inv], rank[flats])
    ids = np.full(N,-1,dtype=np.int32)
    ids[flats] = inv
    # A[F,T] counts chains strictly between bottom and F with rank set T.
    A = np.zeros((len(rep),128),dtype=np.int64)
    A[:,0] = 1
    for u in np.argsort(R):
        h = int(R[u])
        if h < 2:
            continue
        f = int(rep[u])
        sub = ((subs[f>>9][:,None]<<9) | subs[f&511]).ravel()
        v = ids[sub]
        mult = np.bincount(v[v>=0],minlength=len(rep))
        lower = np.flatnonzero(mult)
        for j in range(1,h):
            sel = lower[R[lower]==j]
            b = 1<<(j-1)
            A[u,b:2*b] = mult[sel] @ A[sel,:b]
    beta = A[ids[-1]].copy()
    for j in range(7):
        w = 1<<j
        part = beta.reshape(-1,2*w)
        part[:,w:] -= part[:,:w]
    assert beta.min() >= 0
    g = [0]*4
    for s in range(64):
        if not (s & (s<<1)):
            g[s.bit_count()] += int(beta[127^s])
    assert g[0] == int(parity[rank==8].sum())
    return tuple(g), len(flats)

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def hcoeff(g):
    return tuple(sum(g[i]*comb(7-2*i,j-i) for i in range(4) if 0<=j-i<=7-2*i)
                 for j in range(8))

def scaled(g,p,q):
    return sum(a*p**i*q**(3-i) for i,a in enumerate(g))

allrows = []
for profile in [(2,2,2),(3,2,1),(4,1,1)]:
    key,dirs = profile_data(profile)
    generic = np.minimum(8,occ+dims[Q(1)][dirs])
    groups = defaultdict(list)
    for z in zs:
        r = np.minimum(8,occ+dims[z][dirs])
        dif = generic.astype(np.int16)-r
        changed = np.flatnonzero(dif)
        assert np.all(dif[changed]==1)
        if changed.size:
            dc = dirs[changed]
            assert all(np.all((dc & (7<<s))!=0) for s in (0,3,6))
        g,nf = flag_gamma(r,key)
        delta = disc(g)
        S = Q(delta,(g[0]*g[3])**2)
        groups[(balances[z],g,nf,len(changed),delta)].append(str(z))
        allrows.append((profile,z,g,delta,S))
        if delta <= 0:
            print("PRIORITY",profile,str(z),g,hcoeff(g),delta,flush=True)
    print("profile",profile,"columns: multiplicity, gamma, flats, changed subset ranks, discriminant, z",flush=True)
    for k,v in groups.items():
        print(*k, ",".join(v), flush=True)

best = min(allrows,key=lambda r:r[4])
print("minimum normalized discriminant:",best,"H* ascending:",hcoeff(best[2]))
print("minimum constant and leading coefficients:",min(r[2][0] for r in allrows),min(r[2][3] for r in allrows))
for p,q in [(-1,2),(-1,3),(-1,4),(-1,8),(-1,10),(-1,16),(-1,32)]:
    vals=[scaled(r[2],p,q) for r in allrows]
    print("q^3 G(p/q)",p,q,"range",min(vals),max(vals))
```
