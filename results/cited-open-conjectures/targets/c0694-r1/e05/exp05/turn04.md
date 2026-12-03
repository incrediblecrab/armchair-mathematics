```python
from functools import lru_cache
from itertools import combinations, permutations
from math import gcd
import numpy as np

# Build the entire AGL-invariant ordered four-block projection of the
# AGL/C13 equations. Canonicalize one block at a time by its stabilizer.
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
pts = {sum(1<<i for i in t):t for t in combinations(range(16),4)}
look, reps, H = {}, [], []
def generate(pref,used,stab):
    if len(pref)==3:
        reps.append(pref+(65535^used,))
        H.append(len(stab))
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
N=len(reps)
Q=np.zeros((N,N),np.int64)
words=[]
for r,p in enumerate(reps):
    w=[next(j for j,m in enumerate(p) if m>>i&1) for i in range(16)]
    words.append(w)
    assert index(*p[:3])==r
    for i,j in combinations(range(16),2):
        u,v=w[i],w[j]
        if u==v:
            Q[r,r]+=1
        else:
            s=list(p)
            h=(1<<i)|(1<<j)
            s[u]^=h
            s[v]^=h
            Q[r,index(*s[:3])]+=1
sz=np.array([len(G)//h for h in H])
assert sum(sz)==63063000 and np.all(Q.sum(axis=1)==120)
assert np.all(sz[:,None]*Q==(sz[:,None]*Q).T)
def rankmod(A,p):
    A=A.copy()%p
    k=0
    for j in range(A.shape[1]):
        hits=np.flatnonzero(A[k:,j])
        if not len(hits): continue
        h=k+hits[0]
        A[[k,h]]=A[[h,k]]
        A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,p)%p
        hits=k+1+np.flatnonzero(A[k+1:,j])
        A[hits,j:]=(A[hits,j:]-A[hits,j,None]*A[k,j:])%p
        k+=1
        if k==len(A): break
    return k
rank=rankmod(Q,1009)
print("ordered word orbits, total words, rank mod 1009:",N,sum(sz),rank,flush=True)

# Construct and check both exact rational nullvectors, without using
# character multiplicities to infer the dimension.
sg=np.zeros(256,np.int8)
for p in permutations(range(4)):
    sg[sum(v*(4**i) for i,v in enumerate(p))]=(-1)**sum(p[j]>p[i] for i in range(4) for j in range(i))
def kernel(seed):
    a=bg[:,seed].reshape(-1,4,4)
    masks=np.ascontiguousarray(np.bitwise_or.reduce(a,axis=2))
    masks.sort(axis=1)
    masks=np.unique(masks.view(np.uint64).ravel()).view(np.uint16).reshape(-1,4)
    cols=np.array([[pts[int(m)] for m in row] for row in masks],np.uint8)
    flat=cols.reshape(-1,16)
    neg=np.zeros(len(flat),bool)
    for i,j in combinations(range(16),2): neg ^= flat[:,i]>flat[:,j]
    sign=np.where(neg,-1,1)
    vals=[]
    for w in words:
        v=np.array(w,np.uint8)[cols]
        k=v[:,:,0]+4*v[:,:,1]+16*v[:,:,2]+64*v[:,:,3]
        vals.append(int(np.dot(sign,sg[k].prod(1))))
    assert not np.any(Q@vals)
    return vals
f=kernel(list(range(16)))
g=kernel([0,1,2,3,4,5,6,7,8,9,12,13,10,11,14,15])
def det(i,j): return f[i]*g[j]-f[j]*g[i]
assert rank==N-2 and any(det(0,j) for j in range(N))
def info(i):
    return (''.join(map(str,words[i])),H[i],f[i],g[i])
# An integer left relation annihilating both nullvectors gives an
# obstruction whenever its coefficient sum is nonzero modulo 5.
best=None
for i in range(N):
    for j in range(i):
        d=det(i,j)
        if d%5==0: continue
        for k in range(j):
            u,v=det(j,k),det(k,i)
            if (u+v+d)%5==0: continue
            h=gcd(u,v,d)
            coeff=(u//h,v//h,d//h)
            score=(sum(x!=0 for x in coeff),sum(map(abs,coeff)))
            if best is None or score<best[0]:
                best=(score,coeff,[info(t) for t in (i,j,k)])
    if best and best[0]==(1,1): break
print("short exact integrality witness:",best,flush=True)
if not best:
    i,j=max(((i,j) for i in range(N) for j in range(i) if det(i,j)),
            key=lambda ij:H[ij[0]]*H[ij[1]])
    D=det(i,j)
    bound=6912
    pool=[]
    for x in range(0,bound+1,H[i]):
        for y in range(0,bound+1,H[j]):
            a=(5*x-6912)*g[j]-(5*y-6912)*g[i]
            b=f[i]*(5*y-6912)-f[j]*(5*x-6912)
            pool.append((a,b))
    def ok(t,k):
        v=6912*D+t[0]*f[k]+t[1]*g[k]
        return v%(5*D*H[k])==0 and 0<=v//(5*D)<=bound
    print("anchors, initial choices:",info(i),info(j),len(pool))
    while pool:
        k=min(range(N),key=lambda k:sum(ok(t,k) for t in pool))
        subset=[t for t in pool if ok(t,k)]
        print("constraint and remaining choices:",info(k),len(subset),flush=True)
        if len(subset)==len(pool): break
        pool=subset
```
