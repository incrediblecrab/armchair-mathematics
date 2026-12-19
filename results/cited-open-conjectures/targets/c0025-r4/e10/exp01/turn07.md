```python
import numpy as np
from collections import Counter
from math import lcm, prod
from fractions import Fraction
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

n,N=2058,4030387200
I=np.arange(n,dtype=np.uint16)
v=np.arange(256,dtype=np.uint16)
x=[(v>>(2*i))&3 for i in range(4)]
m=np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]],np.uint16)
s=np.array([sum(m[a,z]<<(2*i) for i,z in enumerate(x)) for a in range(4)],np.uint8)
sq=sum(m[z,z]<<(2*i) for i,z in enumerate(x)).astype(np.uint8)
line=s[1:].min(axis=0)
def lin(g): return s[x[0],g[0]]^s[x[1],g[1]]^s[x[2],g[2]]^s[x[3],g[3]]
def pts(vs): return tuple(sorted({int(line[a]) for a in vs if a}))
bases=[(pts(range(1,16)),pts(range(16,256,16))),
       pts(np.flatnonzero(m[x[0],x[1]]==m[x[2],x[3]])),
       (1,)+pts([a^(b<<4) for a in range(4) for b in range(4)]),
       tuple(a for a in range(1,256) if not a&170)]
def act(t,a,k):
    if k==0: return tuple(sorted(tuple(sorted(int(line[t[b]]) for b in c)) for c in a))
    if k==1: return tuple(sorted(int(line[t[b]]) for b in a))
    if k==2: return (int(line[t[a[0]]]),)+tuple(sorted(int(line[t[b]]) for b in a[1:]))
    return tuple(sorted(int(t[b]) for b in a))
hg=[lin(g) for g in ([103,147,37,183],[166,238,91,97],[174,141,94,33])]+[sq]
obs,ix,off=[],[],[1]
for k,b in enumerate(bases):
    o,j=[b],{b:0}
    for a in o:
        for t in hg:
            c=act(t,a,k)
            if c not in j: j[c]=len(o); o.append(c)
    obs.append(o); ix.append(j); off.append(off[-1]+len(o))
def lift(t):
    return np.array([0]+[off[k]+ix[k][act(t,a,k)] for k,o in enumerate(obs) for a in o],np.uint16)
H=[lift(t) for t in hg]
kg=[lin(g) for g in ([1,5,16,64],[1,6,16,64],[5,4,16,64],[9,4,16,64],[16,64,1,4])]+[sq]
p=((sq&15)|(v&240)).astype(np.uint8)
K,T=[lift(g) for g in kg],[lift(p[g[p]]) for g in kg]
flip=np.full(n,n,np.uint16)
tar=iter([1,0,1651,683,1950,158,501,1082,64,272,1164,604,4])
for a in range(n):
    if flip[a]!=n: continue
    flip[a]=next(tar); o=[a]
    for b in o:
        for g,t in zip(K,T):
            c,y=g[b],t[flip[b]]
            if flip[c]==n: flip[c]=y; o.append(c)
            assert flip[c]==y
assert np.array_equal(flip[flip],I)
G=H+[flip[g[flip]] for g in H[:3]]
U=np.empty((n,n),np.uint16); U[0]=I
o=[0]; seen={0}
for a in o:
    for t in G:
        b=int(t[a])
        if b not in seen: U[b]=t[U[a]]; seen.add(b); o.append(b)
assert len(o)==n
Ui=np.argsort(U,axis=1).astype(np.uint16)
def pg(gs): return PermutationGroup([Permutation(g.tolist()) for g in gs])
hh=pg(H); hh.schreier_sims()
h=int(hh.order())
assert h*n==int(pg(G).order())==N
B=np.array(hh.base)
assert B.tolist()==[1,2,3,4,5]
tr=[np.array([np.array(t[k].array_form,np.uint16) for k in sorted(t)])
    for t in hh.basic_transversals]
assert prod(map(len,tr))==h
def hcols(B):
    z=np.asarray(B,dtype=np.uint16).reshape(1,-1)
    for t in tr[::-1]: z=t[:,z].reshape(-1,z.shape[-1])
    return z
def elem(i):
    w=I
    for t in tr[::-1]:
        i,j=divmod(i,len(t)); w=t[j,w]
    assert i==0
    return w
def pack(z):
    assert z.max()<256
    k=z[:,0].astype(np.uint64)
    for col in z[:,1:].T: k=(k<<8)|col
    return k
keys=pack(hcols(B))
ixs=np.argsort(keys); sk=keys[ixs]
assert np.all(sk[1:]>sk[:-1])
def ids(z):
    k=pack(z); j=np.searchsorted(sk,k)
    assert np.array_equal(sk[j],k)
    return ixs[j]
edges=np.empty((h,len(H)),np.int32)
for j,g in enumerate(H):
    gi=np.argsort(g).astype(np.uint16)
    edges[:,j]=ids(gi[hcols(g[B])])
graph=csr_matrix((np.ones(edges.size,np.int8),edges.ravel(),
                  np.arange(0,edges.size+1,len(H),dtype=np.int32)),shape=(h,h))
nc,lab=connected_components(graph,directed=False)
del graph,edges
hs=np.bincount(lab); _,rep=np.unique(lab,return_index=True)
assert nc==30 and hs.sum()==h
def signature(r):
    used=np.zeros(n,bool); counts=Counter()
    for a in range(n):
        if used[a]: continue
        b=a; l=0
        while not used[b]: used[b]=1; l+=1; b=r[b]
        counts[l]+=1
    return tuple(sorted(counts.items()))
fusions=[]
for i in rep:
    r=elem(int(i)); assert np.array_equal(r[B],hcols(B)[i])
    y=I[r==I]
    hr=Ui[y[:,None],r[U[y[:,None],B]]]
    fusions.append(frozenset(map(int,lab[ids(hr)])))
seen=set(); nonD=0
print("Ambient classes meeting H: [order, size, fixed, H-representative images of base 1..5, number of fused H-classes]",flush=True)
for j,S in enumerate(fusions):
    assert j in S and all(fusions[k]==S for k in S)
    if S in seen: continue
    seen.add(S)
    r=elem(int(rep[j])); z=int((r==I).sum())
    sz,rem=divmod(n*sum(int(hs[k]) for k in S),z)
    assert rem==0 and N%sz==0
    nonD+=sz
    print(lcm(*(a for a,_ in signature(r))),sz,z,r[B].tolist(),len(S),flush=True)
D=N-nonD
print("Class fusion totals:",len(seen),nonD,D,Fraction(D,N),325*D-89*N,flush=True)

# Exact derangement cycle signatures for word candidates; sample
# frequencies are used only for discovery, never for class sizes.
rng=np.random.default_rng(20261207)
patterns={}
w=I
for it in range(2500):
    for j in rng.integers(len(G),size=9): w=G[j][w]
    if np.any(w==I): continue
    sig=signature(w)
    if sig not in patterns: patterns[sig]=[0,it]
    patterns[sig][0]+=1
print("Observed derangement signatures: [order, cycle histogram, occurrences, first walk index]")
for sig,(ct,it) in sorted(patterns.items(), key=lambda p:(lcm(*(a for a,_ in p[0])),p[0])):
    print(lcm(*(a for a,_ in sig)),sig,ct,it)
```
