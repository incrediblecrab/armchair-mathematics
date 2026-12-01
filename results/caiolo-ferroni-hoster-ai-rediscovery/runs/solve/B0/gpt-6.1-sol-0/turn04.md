```python
import itertools, math, random, time
import numpy as np
import sympy as sp

def gamma(h):
    d=len(h)-1; a=list(h); g=[]
    for i in range(d//2+1):
        v=int(a[i]); g.append(v)
        for j in range(d-2*i+1): a[i+j]-=v*math.comb(d-2*i,j)
    assert not any(a), (h,a)
    while len(g)>1 and not g[-1]: g.pop()
    return g

def binary_flats(cols):
    n=len(cols); N=1<<n
    bases=[()] * N
    ranks=np.zeros(N,dtype=np.int8)
    for s in range(1,N):
        bit=s&-s; v=cols[bit.bit_length()-1]; b=bases[s^bit]
        for w in b: v=min(v,v^w)
        if v:
            b=tuple(sorted(b+(v,),reverse=True))
        bases[s]=b; ranks[s]=len(b)
    flat=np.ones(N,dtype=bool)
    for i in range(n):
        k=1<<i
        a=ranks.reshape(-1,2,k)
        flat.reshape(-1,2,k)[:,0,:] &= a[:,0,:]!=a[:,1,:]
    ids=np.flatnonzero(flat)
    order=np.argsort(ranks[ids],kind="stable")
    ids=ids[order]
    return ids,ranks[ids].astype(int)

def chow_truncations(ids,ranks):
    R=int(max(ranks)); L=len(ids)
    F=np.zeros((L,R+1),dtype=np.int64)
    W=np.zeros((L,2*R+2),dtype=np.int64)
    F[0,0]=1; W[0,:R+1]=1
    for i in range(1,L-1):
        k=int(ranks[i])
        below=(ids[:i]&ids[i])==ids[:i]
        c=W[:i][below].sum(axis=0)
        f=-((-1)**k)*(c[:k+1]-c[2*R+1-k:2*R+2])
        assert np.array_equal(f,f[::-1])
        F[i,:k+1]=f
        p=np.cumsum(F[i])
        W[i,:R+1]=(-1)**k*p
        js=np.arange(R+1)+k-R-1
        good=js>=0
        W[i,R+1:][good]=(-1)**k*p[js[good]]
    results=[]
    for k in range(5,R+1):
        keep=ranks<k
        c=W[keep].sum(axis=0)
        h=-((-1)**k)*(c[:k+1]-c[2*R+1-k:2*R+2])
        for j in range(k):
            a=F[ranks==j].sum(axis=0)
            h[k-j:k+1]+=((-1)**(k-j))*a[:j+1]
        assert h[-1]==0 and np.array_equal(h[:-1],h[-2::-1]),h
        results.append((k,[int(v) for v in h[:-1]]))
    return results

def suspicious(h):
    g=gamma(h)
    if len(g)<3: return False
    if len(g)==3: return g[1]**2<4*g[0]*g[2]
    z=np.polynomial.polynomial.polyroots(np.array(g,dtype=float)/max(g))
    return max(abs(v.imag) for v in z)>1e-6

random.seed(2061130)
start=time.time(); tested=0; mats=0; found=None; maxflats=0
while time.time()-start<230:
    mode=random.randrange(5)
    if mode==0:
        vertices=random.randint(7,11)
        edges=list(itertools.combinations(range(vertices),2))
        random.shuffle(edges)
        edges=edges[:random.randint(vertices+1,min(16,len(edges)))]
        cols=[(1<<u)^(1<<v) for u,v in edges]
        description=("graphic",vertices,edges)
    else:
        r=random.randint(5,10); n=random.randint(r+2,min(16,r+7))
        pool=list(range(1,1<<r))
        if mode==1:
            pool=[v for v in pool if v.bit_count()<=2]
        elif mode==2:
            pool=[v for v in pool if v.bit_count()%2==1]
        elif mode==3:
            pool=[v for v in pool if v<(1<<(r-2)) or v.bit_count()<=2]
        cols=random.sample(pool,min(n,len(pool))))
        description=("binary columns",cols)
    ids,ranks=binary_flats(cols); mats+=1
    maxflats=max(maxflats,len(ids))
    for k,h in chow_truncations(ids,ranks):
        tested+=1
        if suspicious(h):
            x=sp.Symbol("x"); p=sp.Poly.from_list(h[::-1],x)
            roots=p.count_roots(-sp.oo,sp.oo)
            if roots<p.degree():
                found=(description,"truncate to rank",k,"H coefficients",h,
                       "gamma",gamma(h),"exact real root count",roots,
                       "degree",p.degree())
                break
    if found: break
print("Matroids:",mats,"matroids including truncations:",tested,
      "largest flat lattice:",maxflats,"seconds:",round(time.time()-start,2))
print("COUNTEREXAMPLE:",found)
```

