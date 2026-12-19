```python
from pathlib import Path
from tempfile import mkdtemp
from functools import cache
from itertools import product, accumulate
from collections import Counter
import gzip, pickle, time
import numpy as np

work = Path(mkdtemp(prefix="mac13-", dir=".")).resolve()
print("Data directory:", work, flush=True)
start = time.monotonic()

@cache
def parts(n, cap=13):
    return ((),) if not n else tuple((x,)+v for x in range(min(n,cap),0,-1) for v in parts(n-x,x))

@cache
def dom(a,m):
    return all(x>=y for x,y in zip(accumulate(a+(0,)*len(m)),accumulate(m)))

@cache
def cells(a):
    return {(i,j):(x-j-1,1+sum(y>j for y in a[i+1:]))
            for i,x in enumerate(a) for j in range(x)}

@cache
def strips(a,h):
    return tuple(tuple(x for x in u if x) for u in product(*(
        range(y,x+1) for x,y in zip(a,a[1:]+(0,)))) if sum(a)-sum(u)==h)

@cache
def factors(a,v):
    # c_a psi_{a/v}/c_v: replace the upper hooks by lower hooks in R minus C.
    A,V=cells(a),cells(v)
    e=Counter(A.values())
    e.subtract(V.values())
    new=A.keys()-V.keys()
    rows={i for i,j in new}
    cols={j for i,j in new}
    for s in V:
        if s[0] in rows and s[1] not in cols:
            x,y=A[s]; z,w=V[s]
            e[x,y]-=1; e[x+1,y-1]+=1
            e[z,w]+=1; e[z+1,w-1]-=1
    assert e[0,0]==0
    return tuple((x,y,p) for (x,y),p in e.items() if p)

def norm(z):
    return max(abs(int(z.min())),abs(int(z.max())))

def safe(z):
    if z.dtype!=object and norm(z)>=2**61:
        return z.astype(object)
    return z

def shift(z,x,y,sign):
    if x>=z.shape[0] or y>=z.shape[1]:
        return z
    z=safe(z)
    dst=z[x:,y:]
    src=z[:z.shape[0]-x,:z.shape[1]-y]
    if sign==1: dst+=src
    else: dst-=src
    return z

def ratio(z,fac):
    for x,y,p in sorted(fac,key=lambda v:-v[2]):
        for _ in range(abs(p)):
            if p>0:
                z=shift(z,x,y,-1)
            else:
                u,v=x,y
                while u<z.shape[0] and v<z.shape[1]:
                    z=shift(z,u,v,1)
                    u*=2; v*=2
    return z

J={((),()):np.ones((1,1),dtype=np.int64)}
F={((),()):[[1]]}
hmax=0
for n in range(1,14):
    ps=parts(n)
    H={}
    for a in ps:
        # J is integral and J(q^-1,t^-1)=(-1)^n q^-Q t^-T J(q,t);
        # hence these rectangular truncations are exact for the result.
        Q=sum(x for x,y in cells(a).values())
        T=sum(y for x,y in cells(a).values())
        fac0=tuple((0,y,-p) for (x,y),p in Counter(cells(a).values()).items() if x==0)
        for m in ps:
            if not dom(a,m): continue
            z=np.zeros((Q+1,T+1),dtype=np.int64)
            for v in strips(a,m[-1]):
                old=J.get((v,m[:-1]))
                if old is None: continue
                term=np.zeros_like(z,dtype=old.dtype)
                term[:old.shape[0],:old.shape[1]]=old
                term=ratio(term,factors(a,v))
                z=safe(z)+safe(term)
            J[a,m]=z
            h=ratio(z[:1].copy(),fac0)[0].tolist()
            while h and not h[-1]: h.pop()
            H[a,m]=h
        assert H[a,a]==[1]
    # Bound the absolute coefficient sum before exact signed Kronecker packing.
    bound={}
    for a in ps:
        for j,m in enumerate(ps):
            if (a,m) not in H: continue
            bound[a,m]=sum(abs(int(x)) for x in J[a,m].flat)+sum(
                bound[a,v]*sum(map(abs,H[v,m])) for v in ps[:j] if (a,v) in bound and (v,m) in H)
    w=max(bound.values()).bit_length()+2
    mask=(1<<w)-1; half=1<<(w-1)
    def pack(row):
        return sum(int(x)<<(w*i) for i,x in enumerate(row) if x)
    def unpack(x):
        ans=[]
        while x:
            d=((x+half)&mask)-half
            ans.append(d); x=(x-d)>>w
        return ans
    Hp={key:pack(h) for key,h in H.items()}
    for a in ps:
        row={}
        for m in ps:
            if (a,m) not in H: continue
            g=[pack(x) for x in J[a,m]]
            for v,old in row.items():
                h=Hp.get((v,m),0)
                if h: g=[x-h*y for x,y in zip(g,old)]
            row[m]=g
            f=[unpack(x) for x in g]
            assert sum(sum(map(abs,x)) for x in f)<=bound[a,m]
            F[a,m]=f
    hmax=max(hmax,w)
    print(n,"pairs",len(H),"packing bits",w,"elapsed",round(time.monotonic()-start,1),flush=True)

with gzip.open(work/"F.pkl.gz","wb",compresslevel=2) as fp:
    pickle.dump(F,fp,protocol=5)
print("Saved exact F pairs:",len(F),"bytes:",(work/"F.pkl.gz").stat().st_size)
print("Degree-two control:", F[(2,),(1,1)])
```
