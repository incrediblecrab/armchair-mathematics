```python
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial
from pathlib import Path
import tempfile
import numpy as np

vec = [2,3,4,5,6,7,8,9,16,17,24,25]  # p=1; vector addition is XOR
E = (1 << len(vec))-1
rank = []
for s in range(E+1):
    basis = {}
    for i,x in enumerate(vec):
        if s >> i & 1:
            while x and x.bit_length() in basis:
                x ^= basis[x.bit_length()]
            if x:
                basis[x.bit_length()] = x
    rank.append(len(basis))
flats = [s for s in range(E+1) if all(rank[s | (1<<i)] > rank[s]
         for i in range(12) if not (s>>i & 1))]
fi = {s:i for i,s in enumerate(flats)}
A, B = 63, E^63
I = [3<<(2*i) for i in range(3)]
J = [3<<(6+2*j) for j in range(3)]
T = [s for s in flats if s&B == s and rank[s]==2 and s.bit_count()==3]
C = [i|j for i in I for j in J]
H = [A|j for j in J] + [B|i for i in I]
assert len(T)==4 and all(s in fi for s in C+H)
assert all([h for h in flats if rank[h]==4 and h&c==c] ==
           sorted(h for h in H if h&c==c) for c in C)

perms = list(permutations(range(3)))
def canonical(rows):
    return min(tuple(sorted(tuple(r[j] for j in p) for r in rows)) for p in perms)
reps = [r for r in combinations_with_replacement(product(range(3), repeat=3),3)
        if canonical(r)==r]
params = np.array([(*sum(r,()),v,w) for r in reps for v in range(2,6)
                   for w in range(3)], dtype=np.int64)
m = params[:,:9].reshape(-1,3,3)
v,w = params[:,-2:].T
cm,rm = m.max(1),m.max(2)
N = len(w)
ones = np.ones(N,dtype=np.int64)
Y = [A,B]+T+C+H+[E]
# -x_C = Y_C - sum_{H>C}Y_H + alpha; -x_H = Y_H-alpha.
n = np.column_stack([2*ones,v,*([ones]*4),params[:,:9],
                     cm-m.sum(1),rm-m.sum(2),
                     w+m.sum((1,2))-cm.sum(1)-rm.sum(1)]).T.copy()
assert len(Y)==len(n)
heights = np.stack([2*(s&A==A)+v*(s&B==B)+sum(s&t==t for t in T)
                    + (params[:,C.index(s)] if s in C else 0)
                    + (cm[:,H.index(s)] if s in H[:3] else 0)
                    + (rm[:,H.index(s)-3] if s in H[3:] else 0)
                    + w*(s==E) for s in flats])
assert np.array_equal(n.sum(0),heights[fi[E]])

# A multiset has degree one after alpha padding iff it and every
# deletion satisfy the rank inequality. E itself is the alpha index.
prev = {():0}
sizes = []
for k in range(1,5):
    good = {}
    for t in combinations_with_replacement(range(len(Y)),k):
        if all(t[:j]+t[j+1:] in prev for j in range(k)):
            u = prev[t[:-1]] | Y[t[-1]]
            if rank[u]>k:
                good[t]=u
    sizes.append(len(good))
    prev=good

power = [None,n,n**2,n**3,n**4]
z = n.copy()
z[-1]-=1  # absorb 1/(1-alpha) before taking homogeneous degree four
bc = [np.ones_like(z)]
for k in range(1,5):
    bc.append(bc[-1]*(z-k+1)//k)
V = np.zeros(N,dtype=np.int64)
X = V.copy()
for t in good:
    exps = [(i,t.count(i)) for i in set(t)]
    coeff=24
    vv=xx=1
    for i,k in exps:
        coeff//=factorial(k)
        vv=vv*power[k][i]
        xx=xx*bc[k][i]
    V+=coeff*vv
    X+=xx
seed = (m.sum((1,2))==0)&(w==0)
assert np.all(V[seed]==24*((v[seed]+4)**2-4)) and np.all(X[seed]==0)

# First exact interval sieve. For relative rank two the intermediate
# flats partition G\U, so this one inequality is necessary and sufficient.
ok = np.ones(N,dtype=bool)
nint=0
for a in flats:
    for b in flats:
        if a&b==a and rank[b]-rank[a]==2:
            mid=[fi[s] for s in flats if s!=a and s!=b and a&s==a and s&b==s]
            ok &= (heights[mid].sum(0)-(len(mid)-1)*heights[fi[a]]
                   <= heights[fi[b]])
            nint+=1
mixed=(m.min((1,2))<=1)&(m.max((1,2))==2)&(m==1).any((1,2))
print("flat counts:",[sum(rank[s]==k for s in flats) for k in range(6)],
      "orbits:",len(reps),"parameters:",N,"nonzero mixed-degree counts:",sizes)
print("seed (v,V,chi):",list(zip(v[seed].tolist(),V[seed].tolist(),X[seed].tolist())))
for name,mask in [('raw',V>0),('rank-two sieve',(V>0)&ok)]:
    mm=mask&mixed
    print(name,"positive volumes",int(mask.sum()),"negative Euler",int((mask&(X<0)).sum()),
          "unequal-positive inputs",int(mm.sum()),"their minimum",int(X[mm].min()) if mm.any() else None)
    if mm.any():
        i=np.flatnonzero(mm&(X==X[mm].min()))[0]
        print("minimizer before full interval test:",params[i].tolist(),"V,chi",int(V[i]),int(X[i]))
print("rank-two intervals",nint)
out=Path(tempfile.mkdtemp(prefix="fano2sum_",dir="."))/"scan.npz"
np.savez_compressed(out,params=params,V=V,X=X,ok=ok,heights=heights.astype(np.int16),
                    flats=flats,ranks=[rank[s] for s in flats])
print("scan artifact:",out)
```
