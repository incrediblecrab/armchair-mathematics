```python
from pathlib import Path
import pickle, time, math
from itertools import accumulate
import numpy as np

start = time.monotonic()
work = Path("/home/runner/work/_temp/w/mac14-pkolwtqk")
with (work/"branch.pkl").open("rb") as f:
    P, J, H = pickle.load(f)
n, m = 14, len(P)
pref = [tuple(accumulate(p+(0,)*(n-len(p)))) for p in P]
def dom(i,j):
    return all(x>=y for x,y in zip(pref[i],pref[j]))
def strict(i,j):
    return (1<len(P[i])<len(P[j]) and
            all(pref[i][r]>pref[j][r] for r in range(len(P[j])-1)))
def Q(p): return sum(x*(x-1)//2 for x in p)
def N(p): return sum(i*x for i,x in enumerate(p))

def pack(c,b):
    v=0
    for a in reversed(c):
        v=(v<<b)+int(a)
    return v
def unpack(v,b):
    v=int(v)
    mask=(1<<b)-1
    half=1<<(b-1)
    c=[]
    while v:
        a=((v+half)&mask)-half
        c.append(a)
        v=(v-a)>>b
    return c

# Bound the coefficient 1-norm of each entry of H^{-1} by the
# absolute-value triangular recurrence, before any radix arithmetic.
norm=[[sum(abs(int(z)) for z in H[p][j]) for j in range(m)] for p in P]
assert all(norm[i][i]==1 and H[P[i]][i,0]==1 for i in range(m))
assert not any(norm[i][j] for i in range(m) for j in range(i))
upper=[[j for j in range(i+1,m) if norm[i][j]] for i in range(m)]
D=[[0]*m for _ in P]
for i in reversed(range(m)):
    D[i][i]=1
    for r in upper[i]:
        for j in range(r,m):
            D[i][j]+=norm[i][r]*D[r][j]
b=2+max(map(max,D)).bit_length()
G=[[0]*m for _ in P]
for i in reversed(range(m)):
    G[i][i]=1
    for r in upper[i]:
        h=pack(H[P[i]][r],b)
        for j in range(r,m):
            if G[r][j]: G[i][j]-=h*G[r][j]
Gcoeff={}
for i in range(m):
    for j in range(i,m):
        if G[i][j]:
            c=unpack(G[i][j],b)
            assert sum(map(abs,c))<=D[i][j] and dom(i,j)
            Gcoeff[i,j]=c

# Use a fresh radix for the integral-monomial matrix times H^{-1}.
# This bound is valid for each individual q-layer of every output.
jbound=max(max(abs(int(x.min())),abs(int(x.max())))*x.shape[2] for x in J.values())
bound=jbound*m*max(sum(map(abs,c)) for c in Gcoeff.values())
b=bound.bit_length()+2
bycol=[[] for _ in P]
for (i,j),c in Gcoeff.items():
    bycol[j].append((i,pack(c,b)))
print("HL inverse entries",len(Gcoeff),"product radix bits",b,flush=True)

col=[1]
for r in range(1,n+1):
    y=col+[0]*r
    for h,z in enumerate(col): y[h+r]-=z
    col=y
F={}
largest=0
degrees=[]
for i,p in enumerate(P):
    x=J[p]
    E=np.zeros(x.shape[:2],dtype=object)
    for h in reversed(range(x.shape[2])):
        E=(E<<b)+x[:,:,h]
    eligible=[dom(i,j) for j in range(m)]
    for j,v in enumerate(P):
        if not eligible[j]: continue
        if not (strict(i,j) or i==j or j==m-1): continue
        z=E[j].copy()
        for r,g in bycol[j]:
            if r!=j and eligible[r]:
                z+=E[r]*g
        layers=[unpack(w,b) for w in z]
        tlen=max(map(len,layers))
        assert tlen and tlen<=n+N(v)+1
        assert i==j or not layers[0]
        if i==j:
            hooks=[(a-jj-1,1+sum(w>jj for w in p[h+1:]))
                   for h,a in enumerate(p) for jj in range(a)]
            ck=[0]*(Q(p)+1)
            ck[0]=1
            for a,l in hooks:
                for h in reversed(range(len(ck)-a)):
                    ck[h+a]-=ck[h]<<(l*b)
            assert ck==list(z)
        if j==m-1:
            assert all(not a for a in layers[:-1]) and layers[-1]==col
        if strict(i,j):
            peak=max(max(map(abs,c),default=0) for c in layers)
            largest=max(largest,peak)
            A=np.zeros((len(layers),tlen),dtype=np.int64 if peak<1<<63 else object)
            for h,c in enumerate(layers): A[h,:len(c)]=c
            F[p,v]=A
            degrees.append((len(layers)-1,tlen-1))
assert len(F)==5593
with (work/"F.pkl").open("xb") as f:
    pickle.dump(F,f,protocol=5)
print("saved coordinates",len(F),"bytes",(work/"F.pkl").stat().st_size,
      "max |[q^a t^b] F|",largest,"max q,t degrees",tuple(map(max,zip(*degrees))),
      "seconds",round(time.monotonic()-start,2))
```
