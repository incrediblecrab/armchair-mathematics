```python
import os
for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[v] = "1"
from pathlib import Path
from fractions import Fraction as F
from math import lcm
import random, signal, time
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

root = Path("co1-residues-swo15xe7")
if not (root/"reps.npz").is_file():
    raise FileNotFoundError("Turn 3's exact lattice representatives did not persist")
lat = np.load(root/"lattice.npz")
rep = np.load(root/"reps.npz")
B, J = (lat[k].astype(np.int64) for k in ("B","J"))
W = np.concatenate((lat["V"],-lat["V"])).astype(np.int32)
WC = (W@J.T)//8
assert np.array_equal(WC@B.T,W)
E = np.eye(24,dtype=np.int64)
N = 4157776806543360000
rng = np.random.default_rng(20261202)
wh = rng.integers(10**9,10**12,24,dtype=np.int64)
whash = W@wh
sort = np.argsort(whash)
shash = whash[sort]
assert np.all(shash[1:]>shash[:-1])
def indices(rows):
    h = rows@wh
    ix = sort[np.searchsorted(shash,h)]
    assert np.array_equal(rows,W[ix])
    return ix

def addrow(piv,row):
    u = row.astype(np.int64)%1009
    for j in sorted(piv):
        if u[j]:
            u=(u-u[j]*piv[j])%1009
    nz=np.flatnonzero(u)
    if not len(nz): return False
    j=int(nz[0])
    piv[j]=u*pow(int(u[j]),-1,1009)%1009
    return True

def numden(M):
    den=lcm(*(int(x.q) for x in M))
    return np.array(M*den,dtype=np.int64),den

def centralizer(R,n):
    # Work in Co0. Odd-power traces distinguish R from -R for
    # every representative here, so the centralizer in Co1 is half as big.
    powers=[8*E]
    for j in range(1,n+1):
        m=powers[-1]@R
        assert not np.any(m%8)
        powers.append(m//8)
    assert np.array_equal(abs(powers[n]),8*E)
    assert any(np.trace(powers[j]) != 0 for j in range(1,n+1,2))
    wr=W@R.T
    assert not np.any(wr%8)
    perm=indices(wr//8).astype(np.int32)
    ids=np.arange(len(W),dtype=np.int32)
    orbit=[ids]
    for j in range(1,n):
        orbit.append(perm[orbit[-1]])
    orbit=np.array(orbit)
    key=np.zeros(len(W),dtype=np.int64)
    for j in range(1,n//2+1):
        key+=int(rng.integers(10**8,10**11))*np.einsum("ij,ij->i",W,W[orbit[j]])
    _,label=np.unique(key,return_inverse=True)
    label=label.ravel()
    piv={}; src=[]; levels=[]
    while len(src)<24:
        z=rng.integers(1,1009,24)
        for j in sorted(piv,reverse=True):
            z[j]=0; z[j]=-int(piv[j]@z)%1009
        outside=W@z%1009!=0
        assert np.any(outside)
        abc=rng.integers(-300000,300001,len(src),dtype=np.int64)
        pr=W@(W[src].T@abc) if src else np.zeros(len(W),dtype=np.int64)
        _,inv,mult=np.unique(pr*(1+int(label.max()))+label,
                             return_inverse=True,return_counts=True)
        counts=mult[inv.ravel()]
        options=np.flatnonzero(outside & (counts==counts[outside].min()))
        best=None
        for i in rng.choice(options,min(len(options),16),replace=False):
            pp=piv.copy(); js=[]
            for j,y in enumerate(orbit[:,i]):
                if addrow(pp,W[y]): js.append(j)
            if best is None or len(js)>len(best[1]): best=(int(i),js,pp)
        i,js,piv=best
        pool=np.flatnonzero(label==label[i])
        levels.append(dict(i=i,js=js,pool=pool,w=W[pool],abc=abc,value=int(pr[i]),k=len(src)))
        src.extend(orbit[js,i].tolist())
        # Column HNF tests whether the partial isometry maps the
        # saturation of the source sublattice into the Leech lattice.
        hn,hd=numden(hermite_normal_form(Matrix(WC[src])).inv())
        levels[-1]["hn"],levels[-1]["hd"]=hn,hd
    src=np.array(src,dtype=np.int32)
    M,den=numden(8*Matrix(W[src]).inv())
    def candidates(t,Y):
        s=levels[t]
        if len(Y)==0: return s["pool"]
        return s["pool"][(s["w"]@(W[Y].T@s["abc"]))==s["value"]]
    def extend(t,Y,y):
        s=levels[t]; new=np.concatenate((Y,orbit[s["js"],y]))
        if s["hd"]!=1 and np.any(s["hn"]@WC[new]%s["hd"]):
            return None
        return new
    def witness(t,Y):
        if t==len(levels):
            a=M@W[Y]
            if np.any(a%den): return None
            a//=den
            if (np.array_equal(a@a.T,64*E) and np.array_equal(a@R.T,R.T@a)
                    and not np.any((J@a.T@B)%64)):
                return a
            return None
        for y in candidates(t,Y):
            yy=extend(t,Y,y)
            if yy is not None:
                a=witness(t+1,yy)
                if a is not None: return a
        return None
    size=1; gens=[]; factors=[]
    for t in reversed(range(len(levels))):
        s=levels[t]; Y=src[:s["k"]]; cand=candidates(t,Y)
        base=int(np.searchsorted(cand,s["i"]))
        assert cand[base]==s["i"]
        parent=list(range(len(cand)))
        def find(a):
            while parent[a]!=a:
                parent[a]=parent[parent[a]]; a=parent[a]
            return a
        def join_by(a):
            im=indices((W[cand]@a)//8)
            q=np.searchsorted(cand,im)
            assert np.array_equal(cand[q],im)
            for x,y in enumerate(q):
                u,v=find(x),find(int(y))
                if u!=v: parent[v]=u
        for a in gens: join_by(a)
        rejected=[]
        for j,y in enumerate(cand):
            if find(j)==find(base) or any(find(j)==find(h) for h in rejected): continue
            yy=extend(t,Y,y)
            a=None if yy is None else witness(t+1,yy)
            if a is None:
                rejected.append(j)
            else:
                gens.append(a); join_by(a)
                assert find(j)==find(base)
        length=sum(find(j)==find(base) for j in range(len(cand)))
        size*=length; factors.append(length)
    assert size%2==0 and N%(size//2)==0
    return size//2,factors[::-1]

stats={}
out=root/"centralizers.txt"
if out.exists():
    stats={int(a):int(b) for a,b in (s.split() for s in out.read_text().splitlines())}
wanted=[i for i,f in enumerate(rep["fix"]) if f[2]==0 and (f[0] or f[1])]
def timeout(*args): raise TimeoutError
signal.signal(signal.SIGALRM,timeout)
start=time.monotonic()
for i in sorted(wanted,key=lambda i:-int(rep["orders"][i])):
    if i in stats: continue
    remain=260-(time.monotonic()-start)
    if remain<3: break
    signal.setitimer(signal.ITIMER_REAL,min(25,remain))
    try:
        c,factors=centralizer(rep["mats"][i].astype(np.int64),int(rep["orders"][i]))
    except TimeoutError:
        print("centralizer time limit, id",i,flush=True)
        continue
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
    stats[i]=c
    with out.open("a") as fp: print(i,c,file=fp)
    print("id",i,"order",int(rep["orders"][i]),"fix",rep["fix"][i].tolist(),
          "centralizer in Co1",c,"Co0 orbit factors",factors,flush=True)

frame=F(3425491031,7836294375)
for k,(direct,excess) in enumerate([(F(6205636181,28466380800),F(1016721002364877,2824576634880000)),
                                    (F(714054209,2587852800),F(100575383745497,256779694080000))]):
    fixed_frame=frame-(direct-F(1,13))
    fixed_mass=fixed_frame+sum(F(1,c) for i,c in stats.items() if rep["fix"][i,k])
    moment=excess+fixed_frame+sum(F(int(rep["fix"][i,k]),c) for i,c in stats.items())
    print("type",k+2,"residual fixed-point first moment",1-moment,flush=True)
    assert moment<=1
    if moment==1:
        d=N*(1-fixed_mass)
        print("EXACT D",d,"delta",d/N,"margin",325*d-89*N)
print("Remaining ids:",sorted(set(wanted)-set(stats)))
```
