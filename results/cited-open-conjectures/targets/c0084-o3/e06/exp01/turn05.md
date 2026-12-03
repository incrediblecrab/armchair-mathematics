```python
from collections import Counter
import numpy as np

E=(1,0,0,1,0,0)
S=((1,0,-3,-1,0,1),(-1,0,3,1,0,0),(1,1,0,-1,0,0))
roots=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
N=sorted(set(roots)|{(-a,-b) for a,b in roots})
def mul(g,h):
    a,b,c,d,p,q=g; A,B,C,D,P,Q=h
    return (a*A+b*C,a*B+b*D,c*A+d*C,c*B+d*D,a*P+b*Q+p,c*P+d*Q+q)
def tr(a,b): return (1,0,0,1,a,b)
F=[E]
for f in F:
    for s in S[1:]:
        h=mul(f,s)
        if h not in F: F.append(h)
fi={f[:4]:i for i,f in enumerate(F)}
V=[{(f[j],f[j+2]) for f in F} for j in (0,1)]
support=[np.array([max(i*p+j*q for p,q in v) for i,j in N]) for v in V]

# One finite computation for all seeds, without expanding subwords separately.
G=[E]; ids={E:0}; lens=[0]; parents=[None]
for u,g in enumerate(G):
    if lens[u]==86: break
    for j,s in enumerate(S):
        h=mul(g,s)
        if h not in ids:
            ids[h]=len(G); G.append(h); lens.append(lens[u]+1); parents.append((u,j))
R=[[ids.get(mul(g,s),-1) for s in S] for g in G]
down=[()]
bits=[1]
missing=-30000
H=np.full((len(G),12,12),missing,dtype=np.int32)
H[0,0,:]=0
for v in range(1,len(G)):
    u,j=parents[v]
    # Delete one letter from a reduced word for us: all downward
    # reflection neighbors, including noncovers, exactly once.
    D=(u,)+tuple(R[k][j] for k in down[u])
    assert len(D)==lens[v] and min(D)>=0
    down.append(D)
    C=[k for k in D if lens[k]+1==lens[v]]
    mask=1<<v
    for k in C: mask|=bits[k]
    bits.append(mask)
    H[v]=H[C].max(axis=0)
    a,b,c,d,p,q=G[v]; m=fi[a,b,c,d]
    H[v,m]=np.maximum(H[v,m],[i*p+j*q for i,j in N])

# Verify that every integer point of each proposed orientation polygon
# really belongs to the interval. Actual points already satisfy all bounds.
ip=N.index((1,0)); im=N.index((-1,0))
radius=max(H[:,:,ip].max(),H[:,:,im].max())
X=np.arange(-radius,radius+1,dtype=np.int32)[None,None,:]
wrong=Counter(); ex=None
for t in range(0,len(G),96):
    B=H[t:t+96]
    lo=np.full((len(B),12,X.shape[-1]),-30000,dtype=np.int32); hi=-lo
    for j,(a,b) in enumerate(N):
        if b>0: hi=np.minimum(hi,(B[:,:,j,None]-a*X)//b)
        if b<0: lo=np.maximum(lo,-((B[:,:,j,None]-a*X)//(-b)))
    count=np.where((X<=B[:,:,ip,None]) & (-X<=B[:,:,im,None]),
                   np.maximum(0,hi+1-lo),0).sum(axis=(1,2))
    for k,n in enumerate(count,t):
        if n!=bits[k].bit_count():
            wrong[lens[k]]+=1
            if ex is None: ex=(G[k],lens[k],bits[k].bit_count(),int(n))
print("ball, incidences, polygon failures:",len(G),sum(b.bit_count() for b in bits),sorted(wrong.items()),ex,flush=True)

# For fixed f,g a valid top is f t_(A,B) g with the intermediate
# alcove strictly dominant. Saturate at A=B=3, checking two further
# orbit additions in each unbounded coordinate.
def valid(A,B,g): return min(12*A+g[0]+g[1],12*B+g[2]+g[3])>0
def idx(A,B,f,g): return ids[mul(f,mul(tr(A,B),g))]
def shift(H0,dA,dB):
    return np.where(H0==missing,missing,H0+dA*support[0]+dB*support[1])
inc=Counter(); fail=Counter(); seeds=set(); first=None
for A in range(6):
    for B in range(6):
        for f in F:
            for g in F:
                if not valid(A,B,g): continue
                v=idx(A,B,f,g)
                a,b=min(A,3),min(B,3)
                seed=idx(a,b,f,g); seeds.add(seed)
                pred=shift(H[seed],A-a,B-b)
                if not np.array_equal(pred,H[v]) and first is None:
                    first=(A,B,f,g,v)
                for j,(d,e) in enumerate(((1,0),(0,1))):
                    if A<d or B<e or not valid(A-d,B-e,g): continue
                    key=(j,(A if d else B)-1,int((B if d else A)==0))
                    inc[key]+=1
                    fail[key]+=int(not np.array_equal(H[v],shift(H[idx(A-d,B-e,f,g)],d,e)))
print("seed tops",len(seeds),"first failed support extrapolation",first)
print("one-step failures / checks (direction, old coordinate, other coordinate zero):",
      [(k,fail[k],inc[k]) for k in sorted(inc)])
print("orbit support slopes:",list(zip(N,*support)))

# Why checking TWO extra orbit additions suffices: for a seed real
# polygon K given by the twelve support inequalities, K+n conv(V)+m
# conv(U) has the predicted supports and no new facet normals (dimension
# two). For n>=3, write the n conv(V) summand using at most three vertices
# of V, with nonnegative coefficients summing to n. One coefficient is
# >=1. Subtract that integer vertex to return to the preceding polygon,
# preserving integrality. Similarly for m. Thus verified saturation for
# 0<=n,m<=2, plus the exact subword orbit recurrence, implies saturation
# for all n,m. Check the real orbit polygon edge normals as well.
def det(u,v): return u[0]*v[1]-u[1]*v[0]
for v in V:
    for p in v:
        for q in v-{p}:
            edge=(q[0]-p[0],q[1]-p[1])
            if all(det(edge,(r[0]-p[0],r[1]-p[1]))>=0 for r in v):
                assert any(a*edge[0]+b*edge[1]==0 for a,b in N)
print("orbit polygon normal check passed")
```
