```python
from pathlib import Path
import numpy as np
from collections import defaultdict, Counter, deque
from itertools import combinations
from math import gcd, factorial
from fractions import Fraction

d = np.load("held2058_experiment_h.npz")
A, gens, size, orders, F = (d[k] for k in ("A","gens","size","orders","F"))
N, n, h = 4030387200, 2058, 1958400
f = 1 + F.sum(axis=0)
buckets = defaultdict(list)
for i,(o,z) in enumerate(zip(orders,f)):
    buckets[int(o),int(z)].append(i)
def partitions(xs):
    if not xs:
        yield []
    else:
        a,*tail=xs
        for p in partitions(tail):
            yield [[a]]+p
            for j in range(len(p)):
                yield p[:j]+[[a]+p[j]]+p[j+1:]
def admissible(block,z):
    m = sum(int(size[i]) for i in block)
    c,rem = divmod(z*h,m)
    return not rem and N%c==0 and all(c%(h//int(size[i]))==0 for i in block)
for (o,z),ii in sorted(buckets.items()):
    pp=[p for p in partitions(ii) if all(admissible(b,z) for b in p)]
    print("order,fix,H-class sizes,admissible ambient partitions:",
          o,z,[int(size[i]) for i in ii],len(pp))
print("Conditional only: D, delta, margin",N-n*sum(Fraction(int(m),int(z)) for m,z in zip(size,f)),
      Fraction(2380108800,N),325*2380108800-89*N,flush=True)

M=np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]],np.uint8)
V=np.arange(256,dtype=np.uint16)
X=np.array([(V>>(2*i))&3 for i in range(4)],np.uint8)
S=np.array([sum(M[a,X[i]].astype(np.uint16)<<(2*i) for i in range(4)) for a in range(4)],np.uint8)
sq=sum(M[X[i],X[i]].astype(np.uint16)<<(2*i) for i in range(4)).astype(np.uint8)
Q=M[X[0],X[1]]^M[X[2],X[3]]
def vmap(g):
    return S[X[0],g[0]]^S[X[1],g[1]]^S[X[2],g[2]]^S[X[3],g[3]]
line=np.min(S[1:],axis=0)
def pts(vs):
    return tuple(sorted({int(line[v]) for v in vs if v}))
O=[(pts(range(1,16)),pts(range(16,256,16))),
   pts(np.flatnonzero(Q==0)),
   (1,)+pts([a^(b<<4) for a in range(4) for b in range(4)]),
   tuple(sorted(a+4*b+16*c+64*e for a in range(2) for b in range(2)
                for c in range(2) for e in range(2) if a+b+c+e))]
def apply(t,obj,k):
    if k==0: return tuple(sorted(tuple(sorted(int(line[t[x]]) for x in part)) for part in obj))
    if k==1: return tuple(sorted(int(line[t[x]]) for x in obj))
    if k==2: return (int(line[t[obj[0]]]),)+tuple(sorted(int(line[t[x]]) for x in obj[1:]))
    return tuple(sorted(int(t[x]) for x in obj))
HG=[vmap(g) for g in gens]+[sq]
obs=[]; inds=[]; offsets=[]; off=1
for k,b in enumerate(O):
    orb=[b]; ix={b:0}
    for x in orb:
        for t in HG:
            y=apply(t,x,k)
            if y not in ix:
                ix[y]=len(orb); orb.append(y)
    assert len(orb)==[136,136,425,1360][k]
    obs.append(orb); inds.append(ix); offsets.append(off); off+=len(orb)
def lift(t):
    return np.array([0]+[offsets[k]+inds[k][apply(t,x,k)]
                         for k,orb in enumerate(obs) for x in orb],np.uint16)
HP=np.array([lift(t) for t in HG])
decomp=(((A[:,0]<16)&(A[:,1]<16)&(A[:,2]%16==0)&(A[:,3]%16==0))|
        ((A[:,0]%16==0)&(A[:,1]%16==0)&(A[:,2]<16)&(A[:,3]<16)))
quad=np.all(Q[A]==0,axis=1)
flag=(A[:,0]<4)&((A[:,2]&204)==0)
field=np.all(sq[A]==A,axis=1)
def pack(t): return np.ascontiguousarray(t,dtype=np.uint8).reshape(-1,4).view("<u4").ravel()
id4=np.array([1,4,16,64],np.uint8)
def subgens(mask):
    mats=A[mask]; keys=pack(mats); identity=int(np.searchsorted(keys,pack(id4))[0])
    rng=np.random.default_rng(42)
    gg=[]; left=[]; seen={identity}
    while len(seen)!=len(mats):
        g=mats[rng.integers(len(mats))]
        p=np.searchsorted(keys,pack(vmap(g)[mats]))
        assert np.all(keys[p]==pack(vmap(g)[mats]))
        gg.append(g); left.append(p)
        orb=[identity]; seen={identity}
        for j in orb:
            for perm in left:
                y=int(perm[j])
                if y not in seen: orb.append(y); seen.add(y)
    return np.array([lift(vmap(g)) for g in gg]+[HP[-1]])
def orbits(P):
    seen=set(); result=[]
    for a in range(n):
        if a in seen: continue
        orb=[a]; seen.add(a)
        for x in orb:
            for p in P:
                y=int(p[x])
                if y not in seen: seen.add(y); orb.append(y)
        result.append(orb)
    return result
def equiv_images(P,orbit):
    a=orbit[0]; tree={a:0}; seq=[a]; edges=[]
    for i,x in enumerate(seq):
        for j,p in enumerate(P):
            y=int(p[x])
            if y not in tree:
                tree[y]=len(seq); seq.append(y); edges.append((i,j))
    starts=np.arange(n,dtype=np.uint16)
    maps=np.empty((len(seq),n),np.uint16); maps[0]=starts
    for j,(i,k) in enumerate(edges,1): maps[j]=P[k,maps[i]]
    good=np.ones(n,dtype=bool)
    for k,p in enumerate(P):
        for i,x in enumerate(seq):
            good &= maps[tree[int(p[x])]]==p[maps[i]]
    return starts[good]
save={"HP":HP,"offsets":offsets}
for k,mask in enumerate((decomp,quad,flag,field)):
    K=subgens(mask); orb=orbits(K)
    oid=np.empty(n,np.int32)
    for j,o in enumerate(orb): oid[o]=j
    buckets=defaultdict(list)
    for j,o in enumerate(orb):
        targets=equiv_images(K,o)
        peers=tuple(sorted({int(oid[t]) for t in targets if len(orb[oid[t]])==len(o)}))
        maps=sum(len(orb[oid[t]])==len(o) for t in targets)//len(peers)
        buckets[(peers,maps)].append(j)
    C=1; structure=[]
    for (peers,m),members in buckets.items():
        assert list(peers)==members
        r=len(peers); C*=m**r*factorial(r)
        structure.append((len(orb[peers[0]]),r,m))
    print("candidate two-point stabilizer",k,"order",2*int(mask.sum()),
          "orbit structure (length,#isomorphic,automorphisms per orbit)",sorted(structure),
          "centralizer order",C,flush=True)
    save["K"+str(k)]=K
np.savez_compressed("held2058_candidate_actions.npz",**save)
```
