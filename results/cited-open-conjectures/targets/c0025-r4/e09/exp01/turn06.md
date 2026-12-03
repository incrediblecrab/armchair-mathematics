```python
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np

# G2(4): both hexagon actions and both actions on quadratic refinements
# of its invariant symplectic form. No catalogue or class table is input.
q, d = 4, 6
N = q**6 * (q**6-1) * (q*q-1)
F = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]],dtype=np.uint16)
V = np.arange(4096,dtype=np.uint16)
I = np.array([1<<(2*i) for i in range(d)],dtype=np.uint16)
scale = np.zeros((4,len(V)),dtype=np.uint16)
for j in range(d):
    scale |= F[:,(V>>(2*j))&3] << (2*j)
def apply(A,x):
    return np.bitwise_xor.reduce(
        [scale[(x>>(2*j))&3,A[...,j,None]] for j in range(6)],axis=0)
def inv(A):
    r = np.zeros_like(A)
    for i in range(6):
        for j in range(6):
            r[...,i] |= ((A[...,5-j]>>(2*(5-i)))&3) << (2*j)
    return r
def prod(A,B):
    return apply(A,B)
def root(short,t,neg=False):
    a = I.copy()
    # Weights 2a+b,a+b,a,-a,-a-b,-2a-b, after quotienting the
    # invariant zero-weight line in the seven-dimensional Weyl module.
    pairs = [(0,1,t),(2,3,F[t,t]),(4,5,t)] if short else [(1,2,t),(3,4,t)]
    for i,j,z in pairs:
        if neg:
            i,j = j,i
        a[j] ^= z << (2*i)
    return a
def weyl(t):
    x = root(True,t)
    return prod(prod(x,root(True,int(np.flatnonzero(F[t]==1)[0]),True)),x)
tor = prod(weyl(2),weyl(1))
gens = [root(s,t,b) for s in (True,False) for b in (False,True) for t in (1,2)] + [tor]
gp = np.array([apply(g,V) for g in gens])
assert all(np.array_equal(prod(inv(g),g),I) for g in gens)
norm = V.copy()
for x in range(1,len(V)):
    c = next((x>>(2*j))&3 for j in range(6) if (x>>(2*j))&3)
    norm[x] = scale[np.flatnonzero(F[c]==1)[0],x]
points = V[(V!=0)&(V==norm)]
pid = np.full(4096,-1,dtype=int)
pid[points] = np.arange(len(points))
def orbit(seed,step):
    pts = [seed]
    ix = {seed}
    for v in pts:
        for w in step(v):
            if w not in ix:
                ix.add(w)
                pts.append(w)
    return pts

# T is a left transversal for H=G_<e0>. The indicated Chevalley
# generators fix <e0>; reach |G|/1365 distinct matrices to certify H.
T = [I]
pseq = [1]
seen = {1}
for k,x in enumerate(pseq):
    for j,y in enumerate(norm[gp[:,x]]):
        y = int(y)
        if y not in seen:
            seen.add(y)
            pseq.append(y)
            T.append(gp[j,T[k]])
T = np.asarray(T)
assert len(T)==len(points)==1365
TI = inv(T)
hg = [0,1,4,5,6,7,8]
assert np.all(norm[gp[hg,1]]==1)
seen = {I.tobytes()}
a = I[None,:]
levels = [a]
while len(seen) < N//len(T):
    nxt = []
    for j in hg:
        b = gp[j,a]
        take = []
        for i,row in enumerate(b):
            key = row.tobytes()
            if key not in seen:
                seen.add(key)
                take.append(i)
        if take:
            nxt.append(b[take])
    assert nxt and len(seen)<=N//len(T)
    a = np.concatenate(nxt)
    levels.append(a)
H = np.concatenate(levels)
nh = len(H)
assert nh*len(T)==N
del seen,levels
HI = inv(H)
print("G2(4) order certificate:",len(T),nh,N,flush=True)

seedplane = tuple(sorted([1,4,5,1^scale[2,4],1^scale[3,4]]))
planes = np.asarray(orbit(seedplane, lambda v:
    [tuple(sorted(map(int,norm[g[list(v)]]))) for g in gp]),dtype=np.uint16)
assert planes.shape==(1365,5)
def formmap(g):
    # Q_u(x)=x0*x5+x1*x4+x2*x3+sum u_i*x_i^2. Pull back by g.
    coeff = np.zeros(6,dtype=np.uint16)
    for i in range(6):
        for j in range(6):
            z = (g[j]>>(2*i))&3
            coeff[i] |= F[z,z] << (2*j)
    c = np.uint16(0)
    for j in range(6):
        z = np.uint16(0)
        for k in range(3):
            z ^= F[(g[j]>>(2*k))&3,(g[j]>>(2*(5-k)))&3]
        c |= z << (2*j)
    return apply(coeff,V)^c
fg = [formmap(g) for g in gens]
remaining = set(map(int,V))
forms = []
while remaining:
    x = next(iter(remaining))
    orb = orbit(x,lambda v:[int(g[v]) for g in fg])
    remaining.difference_update(orb)
    forms.append(np.array(orb,dtype=np.uint16))
forms.sort(key=len)
assert list(map(len,forms))==[2016,2080]
print("Transitive degrees: 1365, 1365, 2016, 2080",flush=True)

rng = np.random.default_rng(20261206)
W = np.array([1<<(12*i) for i in range(4)],dtype=np.uint64)
def pack(x):
    return x.astype(np.uint64)@W
for _ in range(50):
    B = rng.choice(V[1:],4,replace=False)
    hb = np.unique(pack(apply(H,B)))
    if len(hb)==nh and np.count_nonzero(np.isin(pack(apply(TI,B)),hb))==1:
        break
else:
    raise ArithmeticError("no certified base")
hib,tb = apply(HI,B),apply(T,B)
def signature(g):
    seen = bytearray(len(g))
    cc = Counter()
    for i in range(len(g)):
        j,k = i,0
        while not seen[j]:
            seen[j]=1
            j=int(g[j])
            k+=1
        if k:
            cc[k]+=1
    return tuple(sorted(cc.items()))
def power(g,k):
    r = I.copy()
    while k:
        if k&1:
            r = prod(g,r)
        g = prod(g,g)
        k >>= 1
    return r
def matches(orb,x):
    j = np.minimum(np.searchsorted(orb,x),len(orb)-1)
    return int(np.count_nonzero(orb[j]==x))
rows,orbs,done = [],{},set()
covered = 0
def add(g):
    global covered
    key = g.tobytes()
    if key in done:
        return
    done.add(key)
    perm = apply(g,V)
    sig = signature(pid[norm[perm[points]]])
    ts = pack(apply(TI,perm[tb]))
    if any(matches(orb,ts) for orb in orbs.get(sig,())):
        return
    orb = np.unique(pack(apply(H,perm[hib])))
    assert nh%len(orb)==0
    cen = nh//len(orb)*matches(orb,ts)
    assert cen and N%cen==0
    size = N//cen
    orbs.setdefault(sig,[]).append(orb)
    covered += size
    assert covered<=N
    o = lcm(*(k for k,m in sig))
    fp = int(np.count_nonzero(np.all(np.sort(norm[perm[planes]],axis=1)==planes,axis=1)))
    fm = formmap(g)
    rows.append((o,dict(sig).get(1,0),fp,
                 *(int(np.count_nonzero(fm[v]==v)) for v in forms),size))
    for p in (2,3,5,7,13):
        if o%p==0:
            add(power(g,o//p))
add(I)
for g in gens:
    add(g)
for i in range(6000):
    if covered==N:
        break
    if i%5==0:
        g=I.copy()
        for j in rng.choice([0,1,4,5],size=24):
            g=gp[j,g]
    elif i%5==1:
        g=H[int(rng.integers(nh))]
    else:
        g=prod(T[int(rng.integers(len(T)))],H[int(rng.integers(nh))])
    add(g)
print("class sum / order:",covered,N,"classes:",len(rows),flush=True)
assert covered==N
for col,(name,n) in enumerate(zip(("points","hexagon lines","minus forms","plus forms"),
                                 (1365,1365,2016,2080)),1):
    assert sum(r[col]*r[-1] for r in rows)==N
    miss = sorted((r[0],r[-1]) for r in rows if r[col]==0)
    D=sum(s for _,s in miss)
    print("G2(4)",name,n,"D",D,"delta",Fraction(D,N),"margin",325*D-89*N,
          "missed",sorted(Counter(miss).items()),flush=True)
```
