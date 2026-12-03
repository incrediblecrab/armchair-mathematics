```python
from itertools import permutations, product
from collections import Counter
from math import factorial, prod
import numpy as np
import sympy as sp

# H = S4 wr S4 on positions. H-double-coset labels are G-orbits on
# unordered partitions of the image space into four tetrads.
basis = np.array([(a,b,c,d) for a,b,c,d in permutations(range(1,16),4)
                  if c != a^b and d not in (a^b,a^c,b^c,a^b^c)], dtype=np.uint8)
linear = np.zeros((len(basis),16),dtype=np.uint8)
for i in range(1,16):
    bit=i & -i
    linear[:,i]=linear[:,i^bit]^basis[:,bit.bit_length()-1]
G=(linear[:,None,:]^np.arange(16,dtype=np.uint8)[None,:,None]).reshape(-1,16)
assert len(G)==322560
lut=np.zeros((2,256,len(linear)),dtype=np.uint16)
for k in range(2):
    for i in range(1,256):
        b=i & -i
        lut[k,i]=lut[k,i^b] | np.left_shift(np.uint16(1),linear[:,8*k+b.bit_length()-1].astype(np.uint16))
trans=np.zeros((16,65536),dtype=np.uint16)
for m in range(1,65536):
    b=m & -m
    trans[:,m]=trans[:,m^b] | (np.uint16(1) << (np.arange(16,dtype=np.uint16)^(b.bit_length()-1)))
def orbit(B):
    masks=np.array([trans[:,lut[0,b&255]|lut[1,b>>8]] for b in B])
    masks.sort(axis=0)
    v=masks[3].astype(np.uint64)
    for i in (2,1,0):
        v=(v<<16)|masks[i]
    return np.unique(v)
def key(B):
    return sum(int(m)<<(16*i) for i,m in enumerate(sorted(B)))
reps=[]; orbs=[]; seen={}
def find(B):
    q=key(B)
    if q in seen: return seen[q]
    for j,o in enumerate(orbs):
        i=np.searchsorted(o,np.uint64(q))
        if i<len(o) and int(o[i])==q:
            seen[q]=j
            return j
    o=orbit(B)
    j=len(orbs)
    orbs.append(o); reps.append(tuple(sorted(B))); seen[q]=j
    return j
find((15,240,3840,61440))
N=[]
for B in reps:
    row=Counter()
    for i in range(16):
        for j in range(i):
            m=(1<<i)|(1<<j)
            C=tuple(b^m if (b&m).bit_count()==1 else b for b in B)
            row[find(C)]+=1
    N.append(row)
assert sum(map(len,orbs))==factorial(16)//24**5
D=len(reps)
Q=sp.Matrix(D,D,lambda i,j:N[i][j])
sizes=sp.Matrix([len(o)*24**5//(2*len(G)) for o in orbs])
assert sum(sizes)==32432400 and sp.ones(1,D)*0==sp.zeros(1,D)
assert Q.T*sizes==120*sizes
ker=Q.T.nullspace()
print("relaxed quotient orbits, nullity, orbit sizes:", D,len(ker),list(sizes),flush=True)

# Count the 15 directions of each column by their H-orbit on matchings.
orders=list(permutations(range(4)))
def matchtype(pairs):
    a=[[0]*4 for _ in range(4)]
    for i,j in pairs:
        a[i][j]+=1
        if i!=j: a[j][i]+=1
    k=min(tuple(a[p[i]][p[j]] for i in range(4) for j in range(i,4)) for p in orders)
    return k
cols=[]
for B in reps:
    block=[next(j for j,m in enumerate(B) if m>>x&1) for x in range(16)]
    cols.append(Counter(matchtype((block[x],block[x^d]) for x in range(16) if x<(x^d))
                        for d in range(1,16)))
types=sorted(set.union(*(set(c) for c in cols)))
M=sp.Matrix(len(types),D,lambda i,j:cols[j][types[i]])
# Every matching belongs to 240 even structures. Thus (M*sizes)/120
# is twice the matching orbit size, the balanced target.
rhs=M*sizes/120
assert all(x.q==1 for x in rhs) and sum(rhs)==2*2027025
K=sp.Matrix.hstack(*ker) if ker else sp.zeros(D,0)
print("balance rows, rank on relaxed kernel:",len(types),(M*K).rank(),flush=True)
from sympy.matrices.normalforms import hermite_normal_form
for name,K0 in [('balanced',K*sp.Matrix.hstack(*(M*K).nullspace()) if (M*K).nullspace() else sp.zeros(D,0)),
                ('relaxed',K)]:
    # Select independent coordinates; all other coordinates are forced
    # rational affine functions of these integer pivot counts.
    r=K0.cols
    piv=list(K0.T.rref()[1])
    U=K0*K0[piv,:].inv() if r else sp.zeros(D,0)
    b=sizes/120-U*(sizes[piv,:]/120 if r else sp.zeros(0,1))
    L=sp.ilcm(1,*[int(x.q) for x in list(U)+list(b)])
    from math import gcd
    bad=[]
    for i in range(D):
        coeff=[int(L*v) for v in U.row(i)]
        g=gcd(int(L),*coeff)
        if int(L*b[i])%g: bad.append((i,coeff,int(L*b[i]),g))
    print(name,"free coordinates",piv,"denominator",L,"individual contradictions",bad[:8])
    # Exact lattice inclusion: integer pivot residues can cancel the offset.
    A=(L*U).applyfunc(int).row_join(L*sp.eye(D))
    H=hermite_normal_form(A)
    v=H.inv()*(L*b)
    print(name,"integer feasible (bounds not imposed):",all(x.q==1 for x in v),
          "nonintegral lattice coordinates",[(i,str(x)) for i,x in enumerate(v) if x.q!=1][:8],flush=True)
```
