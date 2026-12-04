```python
from itertools import permutations, combinations
from math import factorial
from collections import Counter
import numpy as np

# Use two structured octads: U = AGL(3,2) wr S2 is entirely even.
# Unlike unstructured tetrad partitions this keeps the parity of each row.
X = tuple(range(16))
U = 2*1344**2
gens = [tuple(x^1 for x in X)] + [
    tuple(x ^ (((x>>j)&1)<<i) for x in X)
    for i in range(4) for j in (1,2,3) if i!=j]
K = [X]
seen = {X}
for a in K:
    for b in gens:
        c = tuple(b[i] for i in a)
        if c not in seen:
            K.append(c)
            seen.add(c)
assert len(K)==2688
T, HR = [], []
for a,b in combinations(X,2):
    T.append(tuple(b if x==a else a if x==b else x for x in X))
    basis = [a^b]
    span = {0,a^b}
    for v in (1,2,4,8):
        if v not in span:
            basis.append(v)
            span |= {w^v for w in span}
    val = [a]
    for v in basis:
        val += [w^v for w in val]
    HR.append(tuple(val.index(x) for x in X))
km,tm,hm = [np.array(a,dtype=np.uint8) for a in (K,T,HR)]

# Number the 30 affine structures on an ordered octad. A row is a
# bijection from F2^3 to the octad. Precomposition by AGL(3,2) is free.
P = list(permutations(range(8)))
idx8 = {a:i for i,a in enumerate(P)}
G8 = []
for i,j,k in permutations(range(1,8),3):
    if i^j==k:
        continue
    for o in range(8):
        G8.append(tuple(o^(i if x&1 else 0)^(j if x&2 else 0)^
                        (k if x&4 else 0) for x in range(8)))
ori = np.full(40320,-1,dtype=np.int16)
nori = 0
for i,a in enumerate(P):
    if ori[i]<0:
        ori[[idx8[tuple(a[x] for x in h)] for h in G8]]=nori
        nori+=1
assert nori==30 and min(ori)>=0

octidx = np.full(65536,-1,dtype=np.int32)
for i,s in enumerate(combinations(range(1,16),7)):
    octidx[1+sum(1<<j for j in s)] = i
bits = 1<<np.arange(16,dtype=np.int32)
fac = [factorial(i) for i in range(8)]
def orient(a):
    # Lehmer rank uses only comparisons, so also works on unsorted octad labels.
    r = np.zeros(len(a),dtype=np.int32)
    for i in range(7):
        z = (a[:,i]>a[:,i+1]).astype(np.int16)
        for j in range(i+2,8):
            z += a[:,i]>a[:,j]
        r += fac[7-i]*z.astype(np.int32)
    return ori[r]
def keys(w):
    a,b=w[:,:8],w[:,8:]
    m=bits[a].sum(1,dtype=np.int32)
    f=(m&1)!=0
    i,j=orient(a),orient(b)
    return (octidx[np.where(f,m,65535^m)]*30+np.where(f,i,j))*30+np.where(f,j,i)

orb = np.full(6435*900,-1,dtype=np.int32)
roots,sizes,par = [],[],[]
def discover(v,phase):
    z=np.unique(keys(km[:,v]))
    assert np.all(orb[z]<0) and 2688%len(z)==0
    orb[z]=len(roots)
    roots.append(v.copy())
    sizes.append(len(z))
    par.append(phase)
discover(np.arange(16,dtype=np.uint8),0)
N=[]
for i,v in enumerate(roots):
    w=tm[:,v]
    z=keys(w)
    for j in np.flatnonzero(orb[z]<0):
        if orb[z[j]]<0:
            discover(w[j],1-par[i])
    N.append(orb[z])
n=len(roots)
assert sum(sizes)==factorial(16)//U and min(orb)>=0
I,J=(np.flatnonzero(np.array(par)==v) for v in (0,1))
red=np.full(n,-1,dtype=np.int32)
red[I]=np.arange(len(I))
def row(ids):
    a=red[ids]
    assert min(a)>=0
    return np.bincount(a,minlength=len(I))
A=np.array([row(N[i]) for i in J],dtype=np.int32)
done,B=set(),[]
for i in I:
    if i not in done:
        r=orb[keys(hm[:,roots[i]])]
        assert i in r and done.isdisjoint(map(int,r))
        done.update(map(int,r))
        B.append(row(r))
B=np.array(B,dtype=np.int32)
assert np.all(A.sum(1)==120) and np.all(B.sum(1)==120) and len(done)==len(I)
D=2688//np.array(sizes,dtype=np.int32)[I]
print("even/odd K orbits, even H orbits:",len(I),len(J),len(B),flush=True)
print("even stabilizer distribution:",sorted(Counter(D.tolist()).items()),flush=True)
# f(Ue) is a multiple of D, not D/2, and all odd targets of Ue need coverage.
C=np.vstack((A,B))*D
rhs=np.full(len(C),U,dtype=np.int32)
print("uniform orbit counts nonintegral in",sum(U%(120*D)!=0),"columns",flush=True)
def lift(C,r,p,k):
    q=p**k
    M=(np.column_stack((C,r))%q).astype(np.int32)
    pos,stages=0,[]
    nc=C.shape[1]
    for v in range(k):
        start=pos
        for j in range(pos,nc):
            nz=np.flatnonzero(M[pos:,j]%p)
            if not len(nz): continue
            i=pos+int(nz[0])
            if j!=pos: M[:,[pos,j]]=M[:,[j,pos]]
            if i!=pos: M[[pos,i]]=M[[i,pos]]
            d=pow(int(M[pos,pos]),-1,q)
            M[pos,pos:]=(M[pos,pos:]*d)%q
            idx=np.flatnonzero(M[pos+1:,pos])+pos+1
            for b in range(0,len(idx),96):
                s=idx[b:b+96]
                M[s,pos:]=(M[s,pos:]-M[s,pos,None]*M[pos,pos:])%q
            pos+=1
        tail=M[pos:,pos:]
        assert np.all(tail[:,:-1]%p==0)
        bad=np.count_nonzero(tail[:,-1]%p)
        stages.append((v,pos-start,int(bad)))
        if bad or not np.any(tail): break
        tail//=p
        q//=p
    return stages
print("5-adic stages (valuation, pivots, contradictions):",lift(C,rhs,5,6),flush=True)
# At other primes the rational constant solution suffices if its denominator
# is a unit. Check this columnwise rather than running redundant eliminations.
from fractions import Fraction
print("denominators of exact constant solution x_i=|U|/(120 D_i):",
      sorted({Fraction(U,120*int(d)).denominator for d in D}),flush=True)
```
