```python
from pathlib import Path
src = r'''
from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache
import numpy as np
P = 1009

@lru_cache(None)
def comp(n,d):
    if d < 0: return ()
    if n == 1: return ((d,),)
    return tuple((a,)+b for a in range(d+1) for b in comp(n-1,d-a))

def bump(b,j,k):
    return b[:j]+(b[j]+k,)+b[j+1:]

@lru_cache(None)
def marks(n):
    # Coefficient antisymmetry in slots 0,1. On distinct letters i<j<k,
    # Alt=0 reads c_ijk-c_ikj+c_jki=0.
    words = []
    for i,j in combinations(range(n),2):
        words.extend([(i,j,i),(i,j,j)])
    for i,j,k in combinations(range(n),3):
        words.extend([(i,j,k),(i,k,j)])
    idx = {w:h for h,w in enumerate(words)}
    tab = {}
    for a,b,c in product(range(n),repeat=3):
        i,j = sorted((a,b))
        sign = 1 if a<b else -1
        if a==b: t=()
        elif c<i: t=((idx[c,j,i],sign),(idx[c,i,j],-sign))
        else: t=((idx[i,j,c],sign),)
        tab[a,b,c]=t
    assert len(words)==(n**3-n)//3
    for a,b,c in tab:
        v=np.zeros(len(words),int)
        for word,sgn in [((a,b,c),1),((a,c,b),-1),((b,c,a),1)]:
            for h,z in tab[word]: v[h]+=sgn*z
        assert not np.any(v)
    return words,tab

def echelon(A,kernel=False):
    A=np.array(A,dtype=np.int32,order='C',copy=True)%P
    nr,nc=A.shape
    piv=[]
    for col in range(nc):
        i=len(piv)
        h=np.flatnonzero(A[i:,col])
        if not len(h): continue
        j=i+int(h[0])
        if i!=j: A[[i,j]]=A[[j,i]]
        v=A[i,col:]
        v[:]=v*pow(int(v[0]),-1,P)%P
        ix=np.flatnonzero(A[i+1:,col])+i+1
        # Chunk operations to bound temporary memory.
        for start in range(0,len(ix),128):
            s=ix[start:start+128]
            A[s,col:]=(A[s,col:]-A[s,col,None]*v)%P
        piv.append(col)
        if i+1==nr: break
    if not kernel: return len(piv)
    free=sorted(set(range(nc))-set(piv))
    K=np.zeros((nc,len(free)),dtype=np.int32)
    K[free,np.arange(len(free))]=1
    for i in range(len(piv)-1,-1,-1):
        col=piv[i]
        # At most nc products < P^2; all scalar systems here have nc<=330.
        K[col]=(-A[i,col+1:]@K[col+1:])%P
    return K

@lru_cache(maxsize=1024)
def pure(n,L,base,v):
    # All positive pure orders k=1,...,L are used, including at q=0.
    C=comp(n,L); idx={a:i for i,a in enumerate(C)}
    A=np.zeros((sum(len(comp(n,L-k)) for k in range(1,L+1)),len(C)),np.int32)
    t=0
    for k in range(1,L+1):
        for b in comp(n,L-k):
            for j in range(n): A[t,idx[bump(b,j,k)]]=(base[j]+v*b[j])%P
            t+=1
    K=echelon(A,True)
    assert not np.any((A@K)%P)
    return idx,K

def screen(r,m,B,q,allrows=False):
    n=len(r); W,T=marks(n)
    v=m*q%P; u=tuple((1+q*x)%P for x in r)
    blocks=[]; offsets=[0]; N=0
    for w in W:
        s=tuple(int(w.count(j)>r[j]) for j in range(n))
        base=tuple((u[j]+v*s[j])%P for j in range(n))
        idx,K=pure(n,B-sum(s),base,v)
        pos={tuple(a+h for a,h in zip(b,s)):i for b,i in idx.items()}
        blocks.append((pos,K))
        N+=len(K); offsets.append(offsets[-1]+K.shape[1])
    rows=[]; D=offsets[-1]
    # Singletons {0}, and pairs {0,2}, suffice after the projector:
    # slot 1 is the negative of slot 0 by swap; slot 2 follows by Alt=0.
    # The other pair is zero or a swap, and all triple deletions vanish.
    masks=range(1,8) if allrows else (1,5)
    for k in range(1,B+1):
        for b in comp(n,B-k):
            targets=[bump(b,j,k) for j in range(n)]
            cap=[r[j]+m*b[j] for j in range(n)]
            wt=[(u[j]+v*b[j])%P for j in range(n)]
            for mask in masks:
                keep=[i for i in range(3) if not ((mask>>i)&1)]
                for rem in product(range(n),repeat=len(keep)):
                    if any(rem.count(j)>cap[j] for j in rem): continue
                    a=np.zeros(D,np.int32); w=[0,0,0]
                    for i,h in zip(keep,rem): w[i]=h
                    for j in range(n):
                        for i in range(3):
                            if mask>>i&1: w[i]=j
                        for h,z in T[tuple(w)]:
                            pos,K=blocks[h]
                            a[offsets[h]:offsets[h+1]]+=z*wt[j]*K[pos[targets[j]]]
                    a%=P
                    if a.any(): rows.append(a)
    M=np.array(rows,np.int32).reshape(len(rows),D) if D else np.zeros((0,0),np.int32)
    return N,D,D-echelon(M)
'''
Path('marks21_exp.py').write_text(src)
from marks21_exp import screen
import time, shutil, importlib.util
print("optional:",[(x,importlib.util.find_spec(x) is not None) for x in ('flint','numba','cffi')], "compiler:",shutil.which("g++"))
start=time.monotonic()
for r,m in [((0,0,1,2),3),((0,1,2,2),3),((0,1,2,7),11),((0,1,5,17),37)]:
    for B in range(3,7):
        a=screen(r,m,B,0); b=screen(r,m,B,1); c=screen(r,m,B,83)
        if r==(0,1,2,2) and B==3:
            assert all(screen(r,m,B,q,True)==s for q,s in [(0,a),(1,b),(83,c)])
        print(r,m,B,'columns,pure-null,full-null:',a,b,c,flush=True)
print("seconds",round(time.monotonic()-start,2))
```
