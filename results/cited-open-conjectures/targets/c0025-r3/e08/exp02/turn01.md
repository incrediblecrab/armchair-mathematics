```python
from fractions import Fraction
from itertools import combinations
from collections import Counter
import random, shutil, subprocess
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

# Use the local character tables as an independent exact test if available.
if shutil.which("gap"):
    s = r'''
if LoadPackage("ctbllib") <> fail then
  g := CharacterTable("Co1");;
  if g <> fail then
    for name in Maxes(g) do
      h := CharacterTable(name);
      if h <> fail and Size(g)/Size(h) in [98280,8386560,8292375] then
        f := GetFusionMap(h,g);
        if f <> fail then
          z := Difference([1..NrConjugacyClasses(g)],Set(f));
          d := Sum(SizesConjugacyClasses(g){z});
          Print("FUSION ",name," ",Size(g)/Size(h)," ",ClassNames(g){z},
                " ",d," ",d/Size(g),"\n");
        fi;
      fi;
    od;
  fi;
fi;
QUIT;
'''
    r = subprocess.run(["gap","-q","-b"],input=s,text=True,capture_output=True,timeout=60)
    print(r.stdout,flush=True)
    if r.stdout.count("FUSION ") == 3:
        raise SystemExit

try:
    from threadpoolctl import threadpool_limits
    limit = threadpool_limits(limits=1)
except ImportError:
    pass

# Integral coordinates, with squared norms divided by 8.
I = np.eye(24,dtype=np.int32)
E = 8*I
poly = sum(1<<j for j in [11,9,7,6,5,1,0])
words = [0]
for j in range(12):
    w = poly<<j
    w |= (w.bit_count()%2)<<23
    words += [u^w for u in words]
C = set(words)
octads = sorted(w for w in C if w.bit_count()==8)
assert len(octads)==759
def bits(w):
    return [j for j in range(24) if w>>j&1]
def vec(w):
    return np.array([w>>j&1 for j in range(24)],dtype=np.int32)
odd = np.ones(24,dtype=np.int32)
odd[0]=-3
raw = np.vstack([E,4*(I[1:]-I[0]),[2*vec(words[1<<j]) for j in range(12)],odd])
B0 = hermite_normal_form(Matrix(raw.T)).T
B = np.array(B0,dtype=np.int32)
Bi = np.array(8*B0.inv(),dtype=np.int32)
assert np.array_equal(B@Bi,E)
def binary_matrix(x):
    y = B@x@Bi
    assert not (y%64).any()
    return (y//64)&1

# Inversion and translation on P^1(23), a Golay sign change, and the sextet involution.
trans = [(j+1)%23 for j in range(23)]+[23]
inv = [23]+[(-pow(j,-1,23))%23 for j in range(1,23)]+[0]
for p in (trans,inv):
    assert all(sum(1<<p[j] for j in bits(words[1<<k])) in C for k in range(12))
T=15
blocks=[T]+[w^T for w in octads if w&T==T]
assert len(blocks)==6 and sum(blocks)==2**24-1
xi=E.copy()
for w in blocks:
    ix=bits(w)
    xi[np.ix_(ix,ix)]-=4
xi[bits(T)] *= -1
gens=[E[trans],E[inv],np.diag(8*(1-2*vec(octads[0]))),xi]
for g in gens:
    binary_matrix(g)
    assert np.array_equal(g@g.T,64*I)

# The complete norm-4 shell, including both signs.
S=np.empty((196560,24),dtype=np.int8)
k=0
for i,j in combinations(range(24),2):
    for a in [-4,4]:
        for b in [-4,4]:
            S[k]=0
            S[k,i],S[k,j]=a,b
            k+=1
signs8=np.array([[(-1 if m>>j&1 else 1) for j in range(8)]
                 for m in range(256) if m.bit_count()%2==0],dtype=np.int8)
for w in octads:
    S[k:k+128]=0
    S[k:k+128,bits(w)]=2*signs8
    k+=128
sg=np.array([1-2*vec(w) for w in words],dtype=np.int8)
for i in range(24):
    S[k:k+4096]=sg
    S[k:k+4096,i]*=-3
    k+=4096
assert k==len(S)
powers2=2**np.arange(24,dtype=np.int32)
def pack(r):
    return (r&1)@powers2
mins=np.zeros(1<<24,dtype=bool)
for t in range(0,len(S),4096):
    v=S[t:t+4096]@Bi
    assert not (v%8).any()
    mins[pack(v//8)]=True
assert mins.sum()==98280
gram=B@B.T//8
def qbatch(r):
    return (((r@B)**2).sum(axis=1)//16)&1
# Count quadratic labels without enumerating the norm-6 shell.
qcount=0
for t in range(0,1<<24,1<<16):
    v=(np.arange(t,t+(1<<16),dtype=np.int32)[:,None]>>np.arange(24,dtype=np.int32))&1
    qb=qbatch(v)
    assert not np.any(qb & mins[t:t+(1<<16)])
    qcount+=int(qb.sum())
degrees=(int(mins.sum()),qcount,(1<<24)-1-int(mins.sum())-qcount)
print("ORBIT LABEL COUNTS",degrees,flush=True)
assert degrees==(98280,8386560,8292375)

def fixed(x):
    rows=binary_matrix(x)^I
    piv={}
    null=[]
    for i,y in enumerate(pack(rows)):
        z=int(y); u=1<<i
        while z:
            p=z.bit_length()-1
            if p not in piv:
                piv[p]=(z,u)
                break
            a,b=piv[p]; z^=a; u^=b
        if not z:
            null.append(u)
    if len(null)==24:
        return degrees
    vs=np.array([0],dtype=np.int32)
    for u in null:
        vs=np.concatenate((vs,vs^u))
    a=int(mins[vs].sum())
    r=(vs[:,None]>>np.arange(24,dtype=np.int32))&1
    b=int(qbatch(r).sum())
    return a,b,len(vs)-1-a-b

def mul(a,b):
    return (a@b)//8
def xpowers(x,n):
    l=[E]
    for _ in range(n):
        l.append(mul(l[-1],x))
    return l
def fingerprint(x):
    ps=xpowers(x,24)
    tr=tuple(int(np.trace(y))//8 for y in ps[1:])
    neg=tuple((-a if i%2==0 else a) for i,a in enumerate(tr))
    return min(tr,neg),tr==neg

# A centralizer bound directly in Aut(Leech), without any class-size table.
# After fixing earlier seeds, a commuting isometry fixes all their translates.
# Images of the next norm-4 seed must have the same dot products against
# those translates and the same autocorrelations under x.
Sf=S.astype(np.float32)
rng=random.Random(274325)
pilot=S[rng.sample(range(len(S)),32)].astype(np.int32)
def extend(rows,old):
    piv=old.copy()
    new=[]
    for r in rows:
        v=r.copy()%101
        for pos,z in sorted(piv.items()):
            v=(v-v[pos]*z)%101
        nz=np.flatnonzero(v)
        if len(nz):
            pos=int(nz[0])
            piv[pos]=(v*pow(int(v[pos]),-1,101))%101
            new.append(r)
        if len(piv)==24: break
    return piv,new
def central_bound(x):
    ps=xpowers(x,24)
    piv={}; known=[]
    bound=1
    while len(piv)<24:
        # Rank over F_101 certifies independence over Q.
        best=None
        for u in pilot:
            orb=np.array([(u@y)//8 for y in ps[:24]])
            pp,new=extend(orb,piv)
            if new and (best is None or len(pp)>len(best[0])):
                best=pp,new,u,orb
                if len(pp)==24: break
        assert best is not None
        pp,new,u,orb=best
        cand=Sf
        for z in known:
            cand=cand[(cand@z.astype(np.float32))==int(u@z)]
        cur=cand
        X=x.astype(np.float32)/8
        for i in range(1,25):
            cur=cur@X
            tgt=int(u@((u@ps[i])//8))
            keep=np.einsum("ij,ij->i",cur,cand)==tgt
            if not keep.all():
                cur,cand=cur[keep],cand[keep]
        # All float32 dot products above are exact: coordinates are integral,
        # squared norm 32, and division by 8 is exact in binary arithmetic.
        assert len(cand)
        bound*=len(cand)
        piv=pp
        known.extend(new)
    return bound

# Random words only locate representatives: no sampled frequency is used
# as a class weight. Distinct signed trace fingerprints certify disjointness.
walk=E.copy()
reps={}; freq=Counter()
pool=gens[:]
for _ in range(18):
    a=E
    for __ in range(15): a=mul(a,rng.choice(gens))
    pool.append(a)
for _ in range(1600):
    for __ in range(4): walk=mul(walk,rng.choice(pool))
    key,same=fingerprint(walk)
    freq[key]+=1
    if key not in reps:
        reps[key]=(walk.copy(),same,fixed(walk))
print("DISTINCT FINGERPRINTS",len(reps),"SAMPLE ZEROS",
      [sum(freq[k] for k,(_,_,f) in reps.items() if not f[i]) for i in range(3)],flush=True)
lower=[Fraction(0) for _ in degrees]
for key in sorted(reps,key=freq.get,reverse=True):
    x,same,f=reps[key]
    if all(f): continue
    cb=central_bound(x)
    mass=Fraction(1 if same else 2,cb)
    for i,fi in enumerate(f):
        if fi==0: lower[i]+=mass
    print("CLASS",key,"FIX",f,"C0_UPPER",cb,"MASS_LOWER",mass,flush=True)
    if all(d>Fraction(89,325) for d in lower): break
print("CERTIFIED LOWER BOUNDS",*[str(d) for d in lower],flush=True)
```
