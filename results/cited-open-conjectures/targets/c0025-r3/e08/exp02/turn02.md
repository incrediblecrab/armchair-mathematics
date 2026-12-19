```python
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
import random, time
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
try:
    from threadpoolctl import threadpool_limits
    limit = threadpool_limits(limits=1)
except ImportError:
    pass

start = time.monotonic()
I = np.eye(24, dtype=np.int32)
E = 8*I
def mul(x,y):
    return (x@y)//8
def bits(w):
    return [i for i in range(24) if w>>i&1]
def vec(w):
    return np.array([w>>i&1 for i in range(24)], dtype=np.int32)
poly = sum(1<<j for j in (11,9,7,6,5,1,0))
words = [0]
for j in range(12):
    w = poly<<j
    w |= (w.bit_count()%2)<<23
    words += [u^w for u in words]
octads = sorted(w for w in words if w.bit_count()==8)
odd = np.ones(24,dtype=np.int32)
odd[0] = -3
raw = np.vstack([E,4*(I[1:]-I[0]),[2*vec(words[1<<j]) for j in range(12)],odd])
BM = hermite_normal_form(Matrix(raw.T)).T
B = np.array(BM,dtype=np.int32)
Bi = np.array(8*BM.inv(),dtype=np.int32)
assert np.array_equal(B@Bi,E)
T = E[[(i+1)%23 for i in range(23)]+[23]]
J = E[[23]+[(-pow(i,-1,23))%23 for i in range(1,23)]+[0]]
D = np.diag(8*(1-2*vec(octads[0])))
X = E.copy()
for w in [15]+[w^15 for w in octads if w&15==15]:
    ij = bits(w)
    X[np.ix_(ij,ij)] -= 4
X[:4] *= -1
for h in (T,J,D,X):
    assert np.array_equal(h@h.T,64*I) and not (B@h@Bi%64).any()

# Exactly one member of each opposite pair of minimal vectors.
shell = []
for i,j in combinations(range(24),2):
    for b in (-4,4):
        v = np.zeros(24,dtype=np.int32)
        v[i],v[j] = 4,b
        shell.append(v[None,:])
s8 = np.array([[1-2*(m>>j&1) for j in range(8)]
               for m in range(256) if m%2==0 and m.bit_count()%2==0],dtype=np.int32)
for w in octads:
    A = np.zeros((64,24),dtype=np.int32)
    A[:,bits(w)] = 2*s8
    shell.append(A)
sg = np.array([1-2*vec(w) for w in words])
for i in range(24):
    A = sg.copy()
    A[:,i] *= -3
    shell.append(A[A[:,0]>0])
S = np.concatenate(shell)
assert S.shape==(98280,24)
Sf = S.astype(np.float32)
weights = 1<<np.arange(24,dtype=np.int32)
mins = np.zeros(1<<24,dtype=bool)
mins[((S@Bi//8)&1)@weights] = True
assert mins.sum()==len(S)
def fixed(x):
    rows = (((B@x@Bi//64)&1)^I)@weights
    piv = {}
    vs = np.array([0],dtype=np.int32)
    for i,r in enumerate(rows):
        z,u = int(r),1<<i
        while z:
            p = z.bit_length()-1
            if p not in piv:
                piv[p] = z,u
                break
            b,c = piv[p]
            z,u = z^b,u^c
        if not z:
            vs = np.concatenate([vs,vs^u])
    r = ((vs[:,None]>>np.arange(24))&1)@B
    a = int(mins[vs].sum())
    b = int((((r*r).sum(axis=1)//16)&1).sum())
    return a,b,len(vs)-1-a-b

def powers(x):
    ps = [E]
    while True:
        y = mul(ps[-1],x)
        if abs(int(y.trace()))==192:
            sign = int(y[0,0])//8
            assert np.array_equal(y,sign*E)
            return ps,sign
        ps.append(y)
        assert len(ps)<100
def at(ps,sign,k):
    return -ps[k%len(ps)] if sign==-1 and (k//len(ps))&1 else ps[k%len(ps)]
def signed_key(ps,sign,a=1):
    tr = tuple(int(at(ps,sign,a*i).trace())//8 for i in range(1,9))
    return len(ps), min(tr,tuple((-v if i%2==0 else v) for i,v in enumerate(tr)))

# A word entry e means T^(e mod 23) J D^(e div 23) X.
blocks = []
for d in range(2):
    t = E
    for i in range(23):
        blocks.append(mul(mul(mul(t,J),D if d else E),X))
        t = mul(t,T)
rng = random.Random(274325)
reps = {}
freq = {}
for _ in range(1400):
    word = tuple(rng.randrange(46) for _ in range(rng.randrange(5,13)))
    x = E
    for e in word:
        x = mul(x,blocks[e])
    ps,sign = powers(x)
    if len(ps)<15: continue
    key = signed_key(ps,sign)
    freq[key] = freq.get(key,0)+1
    if key not in reps or (len(word),word)<(len(reps[key][1]),reps[key][1]):
        reps[key] = (x,word)
print("HIGH-ORDER SIGNED TRACE KEYS",len(reps),flush=True)

def extend(piv,rows):
    piv = piv.copy()
    ks = []
    for k,r in enumerate(rows):
        v = r%101
        for p,z in sorted(piv.items()):
            v = (v-v[p]*z)%101
        nz = np.flatnonzero(v)
        if len(nz):
            p = int(nz[0])
            piv[p] = (v*pow(int(v[p]),-1,101))%101
            ks.append(k)
        if len(piv)==24: break
    return piv,ks

class Budget(Exception):
    pass

def packet(x,deadline):
    ps,sign = powers(x)
    n = len(ps)
    def clock():
        if time.monotonic()>deadline: raise Budget
    # diag[k,i] = <s_i, s_i x^k> in the unscaled coordinates.
    # All float32 intermediates here are exact: scaled matrix entries are
    # dyadic with denominator 8, and even absolute dot sums are below 256.
    diag = np.empty((n,len(S)),dtype=np.int8)
    diag[0] = 32
    for k in range(1,n//2+1):
        A = Sf@(ps[k].astype(np.float32)/8)
        d = np.einsum("ij,ij->i",Sf,A)
        assert np.all(d==d.astype(np.int8))
        diag[k] = d
        if n-k!=k: diag[n-k] = sign*diag[k]
    # Hashes only choose economical seeds; no isometry test uses a hash.
    hashes = np.zeros(len(S),dtype=np.uint64)
    for d in diag[1:n//2+1]:
        hashes = hashes*np.uint64(1000003)+(d.astype(np.int32)+32).astype(np.uint64)
    _,first,counts = np.unique(hashes,return_index=True,return_counts=True)
    order = np.argsort(counts,kind="stable")
    seeds = list(map(int,first[order[:18]]))
    seeds += random.Random(32589).sample(range(len(S)),24)
    piv = {}
    stages = []
    R = []
    while len(R)<24:
        best = None
        for seed in seeds:
            u = S[seed]
            orb = np.array([u@z//8 for z in ps[:24]])
            pp,ks = extend(piv,orb)
            if ks and (best is None or len(pp)>len(best[0])):
                best = pp,ks,seed,orb
                if len(pp)==24: break
        assert best is not None
        piv,ks,seed,orb = best
        stages.append((seed,ks,len(R)))
        R.extend(orb[ks])
    R = np.array(R)
    Rb = R@Bi//8
    inv = Matrix(Rb).inv(method="DM")
    den = lcm(*(int(z.q) for z in inv))
    adj = np.array(inv*den,dtype=np.int64)
    assert np.array_equal(adj@Rb,den*I.astype(np.int64))

    def inter(a,s,once):
        clock()
        def Y(k):
            y = at(ps,sign,a*k)
            return -y if s==-1 and k&1 else y
        if any(int(Y(k).trace())!=int(at(ps,sign,k).trace()) for k in range(1,25)):
            return 0
        # A partial map is specified by images of seeds. Commuting with
        # x (or intertwining x with Y(1)) then specifies their orbit images.
        candidates = []
        for stage,(seed,ks,off) in enumerate(stages):
            ix = np.arange(len(S))
            for k in range(1,n//2+1):
                j = a*k
                sg = (s if k&1 else 1)*(sign if (j//n)&1 else 1)
                ix = ix[diag[j%n,ix]==sg*int(diag[k,seed])]
                if not len(ix): return 0
            c = S[ix]
            if stage: c = np.vstack([c,-c])
            candidates.append((c,[Y(k) for k in ks],R[:off]@S[seed]))
        y = Y(1)
        def search(t,V):
            clock()
            if t==len(stages):
                # The unique rational map must preserve the whole lattice,
                # not just the Gram matrix of this full-rank sublattice.
                N = adj@(V@Bi//8)
                if (N%den).any(): return 0
                A8 = Bi@(N//den)@B
                if np.abs(A8).max()>8: return 0
                return int(np.array_equal(A8@A8.T,64*I)
                           and np.array_equal(x@A8,A8@y))
            c,ys,dots = candidates[t]
            for z,d in zip(V,dots):
                c = c[c@z==d]
                if not len(c): return 0
            total = 0
            for v in c:
                W = np.array([v@h//8 for h in ys])
                total += search(t+1,np.vstack([V,W]))
                if once and total: return 1
            return total
        return search(0,np.empty((0,24),dtype=np.int32))

    # First seed image was restricted to one sign; +/- maps pair off.
    # Dividing the lift centralizer by 2 cancels that factor. Anti-
    # commutation contributes an equally large coset precisely if it exists.
    cplus = inter(1,1,False)
    assert cplus and cplus%n==0
    anti = inter(1,-1,True)
    central = cplus*(1+anti)
    units = [a for a in range(1,n) if gcd(n,a)==1]
    key = signed_key(ps,sign)
    assert all(signed_key(ps,sign,a)==key for a in units)
    image,bad = {1},set()
    for a in units:
        if a in image or any((a*pow(b,-1,n))%n in image for b in bad): continue
        if inter(a,1,True) or inter(a,-1,True):
            old = set(image)
            j = a
            while j not in old:
                image.update((j*h)%n for h in old)
                j = (j*a)%n
        else:
            bad.add(a)
    assert all(a in image or any((a*pow(b,-1,n))%n in image for b in bad) for a in units)
    return central,tuple(sorted(image)),Fraction(len(units),central*len(image))

lower = [Fraction(0) for _ in range(3)]
target = Fraction(89,325)
for key in sorted(reps,key=freq.get,reverse=True):
    if time.monotonic()-start>269: break
    x,word = reps[key]
    f = fixed(x)
    if not any(not f[i] and lower[i]<=target for i in range(3)): continue
    try:
        central,image,mass = packet(x,min(start+279,time.monotonic()+14))
    except Budget:
        print("DEFER",key,flush=True)
        continue
    for i in range(3):
        if not f[i]: lower[i] += mass
    print("PACKET",key,"word",word,"fix",f,"C",central,"Aut",image,
          "mass",str(mass),"lower",*[str(v) for v in lower],flush=True)
    if min(lower)>target: break
G = 2**21*3**9*5**4*7**2*11*13*23
print("FINAL LOWER",*[str(v) for v in lower],"element counts",
      *[str(v*G) for v in lower],"gaps",*[str(v-target) for v in lower],flush=True)
```
