```python
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from tempfile import NamedTemporaryFile
from importlib.util import find_spec
from ctypes.util import find_library
from shutil import which
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

print("Local group tools:",
      {k:which(k) for k in ("dreadnaut","bliss","gcc","g++","sage")},
      {k:bool(find_spec(k)) for k in ("igraph","pynauty","sage","mmgroup","rdkit")},
      {k:find_library(k) for k in ("bliss","nauty","igraph")}, flush=True)

I = tuple(range(24))
E = np.eye(24,dtype=np.int16)
poly = sum(1<<i for i in [0,1,5,6,7,9,11])
C = [0]
for j in range(12):
    C += [w ^ (poly<<j) for w in C]
C = [w | ((w.bit_count()%2)<<23) for w in C]
CS = set(C)
octads = [w for w in C if w.bit_count()==8]
bits = lambda w: [i for i in I if w>>i&1]
v = np.ones(24,dtype=np.int16); v[23]=-3
w = np.ones(24,dtype=np.int16); w[23]=5
v0 = np.roll(v,1); w0 = np.roll(w,1)
parents = dict(HS=[w,w0], McL=[w,v0], Co2=[v], Co3=[w])

# Correct the order-110 transcription: coordinate 13 belongs in the
# second 11-cycle. Count its fixed norm-eight vectors directly.
r = [1,17,5,4,18,15,12,3,7,16,10]
s = [2,11,22,19,9,21,20,14,13,8,6]
assert sorted(r+s+[0,23])==list(I)
fix = Counter()
for a,b,c,d in product(range(-2,3),range(-2,3),range(-8,9),range(-8,9)):
    if 11*(a*a+b*b)+c*c+d*d != 64: continue
    y = np.zeros(24,dtype=int); y[r]=a; y[s]=b; y[0]=c; y[23]=d
    m = c%2
    if any(y%2!=m) or sum(y)%8!=4*m: continue
    if sum(1<<i for i in I if int(y[i])%4==m+2) not in CS: continue
    for name in ("HS","McL"):
        if [int(y@u) for u in parents[name]]==[40,8]: fix[name]+=1
for name,n,Dold,old in [("HS",100,26594694,2),("McL",2025,423087104,1)]:
    N=443520*n
    D=Dold+80640*n//old-80640*n//fix[name]
    print(name,"corrected order-11 fix",fix[name],"D",D,
          "delta",Fraction(D,N),"margin",325*D-89*N,flush=True)

def translation(O):
    J=bits(((1<<24)-1)^O); lab={i:0 for i in J}; k=0
    for u in C:
        if u&O: continue
        t={i:x|(((u>>i)&1)<<k) for i,x in lab.items()}
        if len(set(t.values()))==2**(k+1):
            lab=t; k+=1
            if k==4: break
    inv={x:i for i,x in lab.items()}
    return tuple(inv[lab[i]^1] if i in lab else i for i in I)
t=translation(next(O for O in octads if O>>23))
t2=translation(next(O for O in octads if not O>>23))
c=tuple((i+1)%23 if i<23 else i for i in I)
M23=PermutationGroup(Permutation(c),Permutation(t))
M22=M23.stabilizer(0)
assert M23.order()==10200960 and M22.order()==443520
twos={t}; todo=deque([t])
gg=[(q,tuple(np.argsort(q))) for q in (c,t,t2)]
while todo:
    h=todo.popleft()
    for q,qi in gg:
        k=tuple(q[h[qi[i]]] for i in I)
        if k not in twos:
            twos.add(k); todo.append(k)
print("coordinate involutions",len(twos),flush=True)

# Minimal Leech vectors of squared coordinate length 32.
X=[]
for i,j in combinations(I,2):
    for a,b in product((-4,4),repeat=2):
        z=np.zeros(24,dtype=np.int8); z[i]=a; z[j]=b; X.append(z)
sg=np.array([p for p in product((-2,2),repeat=8) if sum(p)%8==0],dtype=np.int8)
for O in octads:
    z=np.zeros((len(sg),24),dtype=np.int8); z[:,bits(O)]=sg; X.extend(z)
sign=np.array([[1-2*((u>>i)&1) for i in I] for u in C],dtype=np.int8)
for i in I:
    z=sign.copy(); z[:,i]*=-3; X.extend(z)
X=np.asarray(X,dtype=np.int8)
assert X.shape==(196560,24)
del z
xc=X.astype(np.int16)
cache={}
for name,vs in parents.items():
    V=np.array(vs,dtype=np.int16)
    values=xc@V.T
    patterns,counts=np.unique(values,axis=0,return_counts=True)
    opt=None
    for p,k in sorted(zip(patterns,counts),key=lambda a:a[1]):
        if k<25 or k>4600: continue
        Y=X[np.all(values==p,axis=1)]
        if np.linalg.matrix_rank(np.vstack((Y,V)))==24:
            opt=(p,k,Y); break
    assert opt is not None
    p,k,Y=opt
    print(name,"anchor shell",tuple(p),"points",k,flush=True)
    cache[name+"X"]=Y
del X,xc

# Find an explicit non-coordinate generator fixing the defining vectors.
# For a Golay sextet, tetradwise R=I-J/2 followed by negation on one
# tetrad is a Leech isometry. Conjugate coordinate isometries by it,
# retaining only matrices verified on the full minimal-vector anchor set.
rng=np.random.default_rng(224)
T=list(twos); T.sort()
for name,vs in parents.items():
    Y=cache[name+"X"]; V=np.stack(vs)
    pos={r.tobytes():j for j,r in enumerate(Y)}
    def act(mat):
        z=Y.astype(np.int16)@mat
        assert np.all(z%4==0)
        return np.array([pos[r.tobytes()] for r in (z//4).astype(np.int8)],dtype=np.int32)
    H=M22 if len(vs)==2 else M23
    gens=[act(4*E[np.array(q.array_form)]) for q in H.generators]
    target={"HS":44352000,"McL":898128000,"Co2":42305421312000,"Co3":495766656000}[name]
    found=False
    for attempt in range(100):
        tet=sum(1<<int(i) for i in rng.choice(24,4,replace=False))
        blocks=[bits(tet)]+[bits(o^tet) for o in octads if o&tet==tet]
        assert len(blocks)==6 and sorted(sum(blocks,[]))==list(I)
        R=2*E.copy()
        for B in blocks: R[np.ix_(B,B)]-=1
        R[blocks[0],:]*=-1
        odd=[i for i,u in enumerate(C) if (tet&u).bit_count()%2]
        A=sign[rng.choice(odd)]
        K=A[:,None]*R
        U=V@K
        mask=sum(1<<i for i in I if any(U[:,i]))
        signs={u&mask:u for u in C}
        typ=[tuple(U[:,i]) for i in I]
        color=[min(z,tuple(-x for x in z)) for z in typ]
        for j in rng.permutation(len(T)):
            q=T[j]
            if any(color[q[i]]!=color[i] for i in I): continue
            need=sum(1<<i for i in I if typ[q[i]]!=typ[i])
            if need not in signs: continue
            d=sign[C.index(signs[need])]
            mat=(K@(d[:,None]*E[list(q)]))@K.T
            if np.count_nonzero(mat)==24: continue
            assert np.array_equal(V@mat,4*V)
            new=act(mat)
            P=PermutationGroup([Permutation(g.tolist()) for g in gens+[new]])
            size=int(P.order())
            print(name,"generated order",size,"target",target,flush=True)
            assert target%size==0
            if size>int(H.order()):
                gens.append(new)
            if size==target:
                found=True; break
        if found: break
    assert found, name
    cache[name+"gens"]=np.stack(gens)
    with NamedTemporaryFile(dir=".",prefix="mathieu_"+name+"_",suffix=".npz",
                            delete=False) as f:
        np.savez_compressed(f,X=Y,gens=cache[name+"gens"])
        print(name,"workspace data",Path(f.name).resolve(),flush=True)
```
