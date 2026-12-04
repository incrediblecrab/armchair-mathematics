```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import reduce, lru_cache
from collections import Counter
from math import gcd
from ctypes.util import find_library
import base64, zlib, time
import numpy as np
import sympy as sp
from scipy.optimize import linprog

start=time.monotonic()
print("local libraries", {s:find_library(s) for s in ("isl","normaliz","cddgmp","ppl","glpk")},flush=True)
orders=sorted(set(permutations((1,1,3,3))))
P=[tuple(np.cumsum(o)[:-1]) for o in orders]
rev=[orders.index(o[::-1]) for o in orders]
types=[s for s in combinations_with_replacement(range(6),3) if s<=tuple(sorted(rev[i] for i in s))]

def lr(a,b,c,cap=2):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    idx={v:i for i,v in enumerate(cells)}
    nb=[(idx.get((i-1,j),-1),idx.get((i,j+1),-1),i) for i,j in cells]
    word=[0]*len(cells); used=[0]*len(c); ans=0
    def rec(k):
        nonlocal ans
        if k==len(nb): ans+=1; return
        up,rt,hi=nb[k]
        if rt>=0: hi=min(hi,word[rt])
        for v in range(0 if up<0 else word[up]+1,hi+1):
            if used[v]==b[v] or (v and used[v]==used[v-1]): continue
            word[k]=v; used[v]+=1; rec(k+1); used[v]-=1
            if ans>=cap:return
    rec(0)
    return ans

horn=[]
for r in range(1,8):
    S=list(combinations(range(8),r))
    part={i:tuple(i[k]-k for k in reversed(range(r))) for i in S}
    wt={i:sum(part[i]) for i in S}
    for i,j,l in combinations_with_replacement(S,3):
        if wt[i]+wt[j]+wt[l]==r*(8-r) and lr(part[i],part[j],part[tuple(7-z for z in l[::-1])])==1:
            horn.extend(sorted(set(permutations((i,j,l)))))
assert len(horn)==8499
q={}
for k,p in enumerate(P):
    val={i:[sum(z<t for z in i) for t in p] for i,_,_ in horn}
    for ax in range(3): q[k,ax]=np.array([val[h[ax]] for h in horn],dtype=np.int64)
rank=np.array([len(i) for i,_,_ in horn])[:,None]
eye=np.eye(9,dtype=np.int64)

def normals(s):
    w=np.concatenate([P[k] for k in s])
    A=8*np.hstack([q[k,ax] for ax,k in enumerate(s)])-rank*w
    g=np.gcd.reduce(abs(A),axis=1)
    assert min(g)>0
    return np.unique(np.vstack((eye,A//g[:,None])),axis=0)

def bitrows(Z):
    return [int.from_bytes(b.tobytes(),"little") for b in np.packbits(Z,axis=1,bitorder="little")]

def cut(R,C,a):
    v=R@a
    if v.min()>=0: return R,C
    p=np.flatnonzero(v>0); m=np.flatnonzero(v<0)
    assert len(p)
    Z=R@C.T==0
    fs=bitrows(Z); rs=bitrows(Z.T); allbits=(1<<len(R))-1
    out=list(map(tuple,R[v>=0].tolist()))
    for i in p:
        for j in m:
            h=fs[i]&fs[j]
            if h.bit_count()<7: continue
            hits=allbits
            while h and hits.bit_count()>2:
                bit=h&-h; h-=bit; hits &= rs[bit.bit_length()-1]
            if hits.bit_count()==2:
                z=tuple(int(v[i])*int(y)-int(v[j])*int(x) for x,y in zip(R[i],R[j]))
                g=reduce(gcd,z); out.append(tuple(x//g for x in z))
    assert len(set(out))==len(out)
    R=np.array(out,dtype=np.int64)
    assert R.min()>=0 and R.max()<10**8
    return R,np.vstack((C,a))

def analyze(A):
    f=linprog(np.ones(9),A_ub=-A,b_ub=-np.ones(len(A)),bounds=(None,None),method="highs")
    if not f.success:
        rows={tuple(a):i for i,a in enumerate(A)}
        for i,a in enumerate(A):
            if tuple(-a) in rows: return None,[(i,1),(rows[tuple(-a)],1)]
        f=linprog(np.zeros(len(A)),A_eq=np.vstack((A.T,np.ones(len(A)))),b_eq=[0]*9+[1],bounds=(0,None),method="highs")
        assert f.success
        ix=np.flatnonzero(f.x>1e-8)
        ns=sp.Matrix(A[ix].T).nullspace()
        assert len(ns)==1
        v=ns[0]; v=v*sp.ilcm(*[z.q for z in v]); v=list(map(int,v))
        if v[0]<0:v=[-z for z in v]
        assert min(v)>0 and not (v@A[ix]).any()
        return None,list(zip(ix.tolist(),v))
    u=np.rint(f.x*20000).astype(np.int64)
    den=A@u
    assert den.min()>0
    R=C=eye
    while True:
        S=A@R.T; bad=S.min(axis=0)<0
        if not bad.any():break
        for i in np.unique(np.argmin(S[:,bad]/den[:,None],axis=0)): R,C=cut(R,C,A[i])
    masks=bitrows(S==0); facets=[]
    for i in sorted(range(len(A)),key=lambda i:-masks[i].bit_count()):
        if not any((masks[i]&masks[j])==masks[i] for j in facets):facets.append(i)
    F=A[sorted(facets)]
    return R,F

# Pull a simplicial cover from the exact face incidences. Use primitive
# rays in the trace lattice, whose index in Z^9 is eight.
def volume_stats(F,R,w):
    R=R*(8//np.gcd(8,R@w))[:,None]
    facets=bitrows(F@R.T==0)
    def simplices(mask,d):
        if mask.bit_count()==d:
            yield [i for i in range(len(R)) if mask>>i&1]
            return
        pivot=min((i for i in range(len(R)) if mask>>i&1),
                  key=lambda i:sum(not (f>>i&1) and bool(f&mask) for f in facets))
        cuts=sorted({mask&f for f in facets if not (f>>pivot&1) and mask&f},key=int.bit_count,reverse=True)
        maximal=[]
        for c in cuts:
            if any(c&b==c for b in maximal):continue
            maximal.append(c)
            for t in simplices(c,d-1):yield t+[pivot]
    hist=Counter()
    for I in simplices((1<<len(R))-1,9):
        # Fraction-free determinant.
        B=R[I].tolist(); prev=1
        for j in range(8):
            k=next(k for k in range(j,9) if B[k][j])
            B[k],B[j]=B[j],B[k]
            p=B[j][j]
            for i in range(j+1,9):
                z=B[i][j]
                for h in range(j+1,9):B[i][h]=(p*B[i][h]-z*B[j][h])//prev
            prev=p
        det=abs(B[-1][-1])
        assert det and det%8==0
        hist[det//8]+=1
    return dict(sorted(hist.items()))

packed=bytearray()
for s in types:
    A=normals(s); R,F=analyze(A)
    tag="".join(map(str,s))
    if R is None:
        print(tag,"strict impossible: positive dependence (sorted-row index, weight)",F,flush=True)
        packed.append(0)
        continue
    assert len(F)<256 and np.abs(F).max()<128
    packed.append(len(F)); packed.extend(F.astype(np.int8).tobytes())
    hist=volume_stats(F,R,np.concatenate([P[k] for k in s]))
    print(tag,"rays",len(R),"facets",len(F),"simplex lattice index:multiplicity",hist,
          "elapsed",round(time.monotonic()-start,1),flush=True)
print("FACETS_B85",base64.b85encode(zlib.compress(packed,9)).decode(),flush=True)
```
