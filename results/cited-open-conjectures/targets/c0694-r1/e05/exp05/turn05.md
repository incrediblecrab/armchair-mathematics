```python
from functools import lru_cache
from itertools import combinations, permutations
from math import lcm
import numpy as np
import sympy as sp

# Compress the affine contradiction to an independently checkable modular
# sum of exact-cover rows. Forget the order of the four label blocks too.
bases = []
for a in range(1,16):
    for b in range(1,16):
        if b == a: continue
        s = (0,a,b,a^b)
        for c in range(1,16):
            if c in s: continue
            h = s + tuple(x^c for x in s)
            for d in range(1,16):
                if d not in h: bases.append(h + tuple(x^d for x in h))
G = (np.array(bases,np.uint8)[:,None,:] ^ np.arange(16,dtype=np.uint8)[None,:,None]).reshape(-1,16)
bg = np.left_shift(np.uint16(1),G)
back = np.left_shift(np.uint16(1),np.argsort(G,axis=1).astype(np.uint8))
pts = dict(sorted((sum(1<<i for i in t),t) for t in combinations(range(16),4)))
look, reps = {}, []
def generate(pref,used,stab):
    if len(pref)==3:
        reps.append(pref+(65535^used,))
        return
    table = look[pref] = {}
    for m,t in pts.items():
        if m&used or m in table: continue
        i,j,k,l=t
        out=bg[stab,i]|bg[stab,j]|bg[stab,k]|bg[stab,l]
        values,first=np.unique(out,return_index=True)
        for v,g in zip(values,stab[first]):
            table[int(v)]=(m,int(g))
        generate(pref+(m,),used|m,stab[out==m])
generate((),0,np.arange(len(G),dtype=np.int32))
ids={p[:3]:i for i,p in enumerate(reps)}
@lru_cache(None)
def undo(g,m):
    i,j,k,l=pts[m]
    return int(back[g,i]|back[g,j]|back[g,k]|back[g,l])
def index(a,b,c):
    x,g=look[()][a]
    y,h=look[(x,)][undo(g,b)]
    z,_=look[(x,y)][undo(h,undo(g,c))]
    return ids[x,y,z]
canon=[min(reps[index(*t)] for t in permutations(p,3)) for p in reps]
U=sorted(set(canon))
N=len(U)
uid={p:i for i,p in enumerate(U)}
assert all(tuple(sorted(p))==p for p in U)
def orbit(p): return uid[canon[index(*p[:3])]]
Q=np.zeros((N,N),np.int64)
for r,p in enumerate(U):
    assert orbit(p)==r
    for i,j in combinations(range(16),2):
        u=next(k for k,m in enumerate(p) if m>>i&1)
        v=next(k for k,m in enumerate(p) if m>>j&1)
        s=list(p)
        s[u]^=(1<<i)|(1<<j)
        s[v]^=(1<<i)|(1<<j)
        Q[r,orbit(s)]+=1
R=24**5//2
assert np.all(Q.sum(axis=1)==120) and R%5!=0
print("unordered affine orbits, odd fiber, forced mean:",N,R,sp.Rational(R,120),flush=True)

# Look for a left modular nullvector whose entries sum to 1 mod 5.
A=np.vstack((Q.T,np.ones(N,dtype=np.int64)))%5
b=np.array([0]*N+[1],dtype=np.int64)
def solve(cols):
    M=np.column_stack((A[:,cols],b))
    piv=[]
    for j in range(len(cols)):
        r=len(piv)
        nz=np.flatnonzero(M[r:,j])
        if not len(nz): continue
        k=r+int(nz[0])
        M[[r,k]]=M[[k,r]]
        M[r]=M[r]*pow(int(M[r,j]),-1,5)%5
        v=M[:,j].copy()
        v[r]=0
        M=(M-v[:,None]*M[r])%5
        piv.append(j)
    if np.any(M[len(piv):,-1]): return None
    h=np.zeros(N,dtype=np.int64)
    for k,j in enumerate(piv): h[cols[j]]=M[k,-1]
    return h

h=solve(list(range(N)))
mod=5
if h is not None:
    rng=np.random.default_rng(16)
    for _ in range(300):
        v=solve(rng.permutation(N).tolist())
        if np.count_nonzero(v)<np.count_nonzero(h): h=v
else:
    # A row-combination fixing the coordinate already identified in the
    # ordered quotient still fixes it after forgetting the block order.
    w="0000112213132332"
    masks=tuple(sum(1<<i for i,c in enumerate(w) if c==str(j)) for j in range(4))
    target=orbit(masks)
    e=sp.eye(N)[:,target]
    v,params=sp.Matrix(Q.T).gauss_jordan_solve(e)
    v=v.subs({t:0 for t in params})
    D=lcm(*(int(x.q) for x in v))
    mod=1
    while D%(5*mod)==0: mod*=5
    h=np.array([int(D*x)%mod for x in v],dtype=np.int64)
assert not np.any((h@Q)%mod) and int(h.sum())*R%mod
print("modulus, nonzero weights, weighted RHS residue:",mod,np.count_nonzero(h),int(h.sum())*R%mod)
print("orbit representatives as four 16-bit masks (bit i = point i), weight:")
for p,x in zip(U,h):
    if x: print(" ".join(f"{m:04x}" for m in p),int(x))
```
