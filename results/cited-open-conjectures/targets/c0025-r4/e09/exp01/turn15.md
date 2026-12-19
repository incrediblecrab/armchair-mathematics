```python
from collections import Counter
from fractions import Fraction
from math import lcm
from pathlib import Path
import tempfile
import numpy as np

# Test the index-416 action of G2(4). Also compute the two possible
# stabilizer histograms for Suz/G2(4), keeping them conditional until
# the embedding of the degree-1365 suborbit is distinguished.
F = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]],dtype=np.uint16)
V = np.arange(4096,dtype=np.uint16)
I = np.array([1<<(2*i) for i in range(6)],dtype=np.uint16)
scale = np.zeros((4,len(V)),dtype=np.uint16)
for j in range(6):
    scale |= F[:,(V>>(2*j))&3] << (2*j)
def apply(A,x):
    return np.bitwise_xor.reduce([scale[(x>>(2*j))&3,A[...,j,None]]
                                  for j in range(6)],axis=0)
def inv(A):
    r = np.zeros_like(A)
    for i in range(6):
        for j in range(6):
            r[...,i] |= ((A[...,5-j]>>(2*(5-i)))&3) << (2*j)
    return r
def power(g,k):
    r = I
    while k:
        if k&1:
            r = apply(g,r)
        g = apply(g,g)
        k >>= 1
    return r
def root(short,t,neg=False):
    a = I.copy()
    pairs = [(0,1,t),(2,3,F[t,t]),(4,5,t)] if short else [(1,2,t),(3,4,t)]
    for i,j,z in pairs:
        if neg:
            i,j = j,i
        a[j] ^= z << (2*i)
    return a
def weyl(t):
    x = root(True,t)
    return apply(apply(x,root(True,int(np.flatnonzero(F[t]==1)[0]),True)),x)
gens = [root(s,t,b) for s in (True,False) for b in (False,True) for t in (1,2)]
gens.append(apply(weyl(2),weyl(1)))
gp = np.array([apply(g,V) for g in gens])
norm = V.copy()
for x in range(1,len(V)):
    c = next((x>>(2*j))&3 for j in range(6) if (x>>(2*j))&3)
    norm[x] = scale[np.flatnonzero(F[c]==1)[0],x]
P = V[(V!=0)&(V==norm)]
pid = np.full(4096,-1,dtype=np.int32)
pid[P] = np.arange(len(P))
pg = pid[norm[gp[:,P]]].astype(np.uint16)

T = [I]
pseq = [1]
seen = {1}
for k,x in enumerate(pseq):
    for j,y in enumerate(norm[gp[:,x]]):
        if int(y) not in seen:
            seen.add(int(y))
            pseq.append(int(y))
            T.append(gp[j,T[k]])
T = np.asarray(T)
N = 251596800
nh = N//1365
assert len(T)==len(P)==1365
TI = inv(T)
hg = [0,1,4,5,6,7,8]
assert np.all(norm[gp[hg,1]]==1)
seen = {I.tobytes()}
a = I[None,:]
levels = [a]
while len(seen)<nh:
    nxt = []
    for j in hg:
        b = gp[j,a]
        take = []
        for i,row in enumerate(b):
            if row.tobytes() not in seen:
                seen.add(row.tobytes())
                take.append(i)
        if take:
            nxt.append(b[take])
    assert nxt and len(seen)<=nh
    a = np.concatenate(nxt)
    levels.append(a)
H = np.concatenate(levels)
HI = inv(H)
del seen,levels
assert len(H)*len(T)==N
rng = np.random.default_rng(20261206)
W = np.array([1<<(12*i) for i in range(4)],dtype=np.uint64)
def pack(x):
    return x.astype(np.uint64)@W
for _ in range(100):
    B = rng.choice(V[1:],4,replace=False)
    hb = np.unique(pack(apply(H,B)))
    if len(hb)==nh and np.count_nonzero(np.isin(pack(apply(TI,B)),hb))==1:
        break
else:
    raise ArithmeticError("base not certified")
hib,tb = apply(HI,B),apply(T,B)
def signature(g):
    g = g.tolist()
    used = bytearray(len(g))
    cc = Counter()
    for i in range(len(g)):
        j,k = i,0
        while not used[j]:
            used[j]=1
            j=g[j]
            k+=1
        if k:
            cc[k]+=1
    return tuple(sorted(cc.items()))
def matches(s,x):
    i = np.minimum(np.searchsorted(s,x),len(s)-1)
    return int(np.count_nonzero(s[i]==x))
def randg(n):
    return apply(T[rng.integers(len(T),size=n)],H[rng.integers(nh,size=n)])
orbs,rows,tried = {},[],set()
covered = 0
def add(g):
    global covered
    key = g.tobytes()
    if key in tried:
        return
    tried.add(key)
    perm = apply(g,V)
    st = signature(pid[norm[perm[P]]])
    ts = pack(apply(TI,perm[tb]))
    if any(matches(s,ts) for s in orbs.get(st,())):
        return
    orb = np.unique(pack(apply(H,perm[hib])))
    assert nh%len(orb)==0
    cen = nh//len(orb)*matches(orb,ts)
    assert cen and N%cen==0
    orbs.setdefault(st,[]).append(orb)
    o = lcm(*(k for k,m in st))
    rows.append((g.copy(),o,N//cen))
    covered += N//cen
    assert covered<=N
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
        g=I
        for j in rng.choice([0,1,4,5],size=24):
            g=gp[j,g]
    elif i%5==1:
        g=H[int(rng.integers(nh))]
    else:
        g=randg(1)[0]
    add(g)
assert covered==N and len(rows)==32
print("G2(4) ambient classes:",len(rows),"sum",covered,flush=True)

def subset_orbit(seed,gs,limit):
    seed = np.sort(np.asarray(seed,dtype=np.uint16))
    ix = {seed.tobytes():0}
    out = [seed]
    perms = []
    for x in out:
        row = []
        for y in np.sort(gs[:,x],axis=1):
            key = y.tobytes()
            if key not in ix:
                if len(out)==limit:
                    return None,None
                ix[key]=len(out)
                out.append(y)
            row.append(ix[key])
        perms.append(row)
    return np.array(out),np.array(perms,dtype=np.uint16).T.copy()
planes,lg = subset_orbit(pid[[1,4,5,9,13]],pg,1365)
assert planes is not None and planes.shape==(1365,5)

# Nominate a J2-invariant subset by (2,3,7)-generation. An exact
# orbit of 416 under the full G2(4), not random-word tests, is the
# acceptance criterion; it certifies a stabilizer of order 604800.
def subgroup_orbit(ps,seed):
    seen = np.zeros(1365,dtype=bool)
    front = np.array([seed])
    seen[front] = True
    while len(front):
        u = np.unique(ps[:,front])
        front = u[~seen[u]]
        seen[front]=True
    return np.flatnonzero(seen)
reps2 = [g for g,o,s in rows if o==2]
reps3 = [g for g,o,s in rows if o==3]
def find416():
    seen_trials = set()
    for step in range(300):
        for x in reps2:
            xp = pid[norm[apply(x,P)]]
            for y0 in reps3:
                u = randg(192)
                ys = apply(u,apply(y0,inv(u)))
                xy = apply(x,ys)
                ys = ys[np.all(power(xy,7)==I,axis=1)]
                if not len(ys):
                    continue
                # Discard pairs producing an element with order divisible
                # by 13. No subgroup of order 604800 can contain one.
                w = ys.copy()
                for _ in range(10):
                    for j in rng.integers(2,size=5):
                        w = apply(ys if j else x,w)
                    keep = np.all(power(w,604800)==I,axis=1)
                    ys,w = ys[keep],w[keep]
                    if not len(ys):
                        break
                for y in ys:
                    key = (x.tobytes(),y.tobytes())
                    if key in seen_trials:
                        continue
                    seen_trials.add(key)
                    ps = np.array([xp,pid[norm[apply(y,P)]]])
                    part = subgroup_orbit(ps,0)
                    if len(part)==1365 or 604800%len(part):
                        continue
                    if len(part)>682:
                        part = np.setdiff1d(np.arange(1365),part)
                    # First try the Hall-Janko near-octagon (315 points).
                    if step<100 and len(part)!=315:
                        continue
                    subsets,sg = subset_orbit(part,pg,416)
                    if subsets is not None and len(subsets)==416:
                        print("degree-416 object: orbit of",len(part),
                              "projective points; nominating matrices (packed columns)",
                              x.tolist(),y.tolist(),flush=True)
                        return subsets,sg
    raise ArithmeticError("no index-416 subset orbit found")
subsets,sg = find416()
def induced(g,A,ix):
    return np.array([ix[w.tobytes()] for w in np.sort(g[A],axis=1)],dtype=np.uint16)
sidx = {v.tobytes():i for i,v in enumerate(subsets)}
lidx = {v.tobytes():i for i,v in enumerate(planes)}
fixed = []
for r,o,s in rows:
    p = pid[norm[apply(r,P)]].astype(np.uint16)
    l,c = induced(p,planes,lidx),induced(p,subsets,sidx)
    fixed.append(tuple(int(np.sum(g==np.arange(len(g)))) for g in (p,l,c)))
for j,n in enumerate((1365,1365,416)):
    assert sum(s*f[j] for (_,_,s),f in zip(rows,fixed))==N
    miss = [(o,s) for (_,o,s),f in zip(rows,fixed) if not f[j]]
    D = sum(s for _,s in miss)
    print("G2(4) degree",n,"D",D,"delta",Fraction(D,N),"margin",325*D-89*N,
          "missed",sorted(Counter(miss).items()),flush=True)
for j,label in enumerate(("projective points","hexagon lines")):
    hist = Counter()
    for (_,_,size),f in zip(rows,fixed):
        hist[1+f[j]+f[2]] += size
    frac = {f:Fraction(1782*s,f) for f,s in hist.items()}
    nonintegral = {f:str(x) for f,x in frac.items() if x.denominator!=1}
    D = N*1782-sum(frac.values())
    print("Suz candidate suborbit",label,"stabilizer histogram",sorted(hist.items()),
          "nonintegral ambient frequencies",nonintegral,"conditional D",D,
          "conditional delta",D/(N*1782),"conditional margin",325*D-89*N*1782,flush=True)

work = Path(tempfile.mkdtemp(prefix="suz-suborbits-",dir="."))
np.savez_compressed(work/"actions.npz",pg=pg,lg=lg,sg=sg,planes=planes,subsets=subsets,
                    reps=np.array([g for g,o,s in rows]),sizes=[s for g,o,s in rows],
                    orders=[o for g,o,s in rows],fixed=fixed,points=P)
print("G2(4) suborbit artifact:",work.name)
```
