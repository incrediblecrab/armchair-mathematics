```python
# Punctured projective fibers: the points kept in the kernel of projection
# need not even span it. Include symmetric iterates to test near-multiple roots.
from math import comb,log,exp,prod,isfinite
from functools import lru_cache
import random,time,numpy as np,sympy as sp

@lru_cache(None)
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

def reg(k,r,n):
    Z=[]
    for i in range(r+1):
        row={}
        for j in range(i,r+1):
            if k=="P":v=gb(r-i,j-i,n)
            elif k=="A":v=(1 if j==0 else n**(r-j)*gb(r-1,j-1,n)) if i==0 else gb(r-i,j-i,n)
            else:v=1 if j==r else comb(n-i,j-i)
            row[j]=v
        Z.append(row)
    return list(range(r+1)),Z

def fiber(N,a,M,q):
    R,Z=N; S,Y=M
    assert a>=R[-1] and S[-1]>0
    tags=[(s,0) for s in range(len(R))]+[(i,t) for t in range(1,len(S)) for i in range(a+1)]
    def rank(tag):
        i,t=tag
        return i+S[t] if t else R[i]
    tags.sort(key=rank); ix={p:i for i,p in enumerate(tags)}
    rows=[]
    for i,t in tags:
        if not t:
            row={ix[k,0]:v for k,v in Z[i].items()}; i=R[i]
        else:row={}
        for u,w in Y[t].items():
            if u:
                for j in range(i,a+1):
                    row[ix[j,u]]=w*gb(a-i,j-i,q)*q**((a-j)*(S[u]-S[t]))
        rows.append(row)
    return [rank(p) for p in tags],rows

def gam(M):
    R,Z=M; n=R[-1]
    E=sum(v for t,v in Z[0].items() if R[t]==1)
    # Use ordinary coefficient vectors to avoid large Kronecker integers.
    Q=[[1],[1]]
    for k in range(2,n+1):
        z=Q[-1]+[0]; w=Q[-2]
        for j,c in enumerate(w):z[j+1]-=c
        Q.append(z[:k//2+1])
    F=[[0]*(k//2+1) for k in R]; F[0]=[1]; W=[[0]*(k//2+1) for k in range(n)]
    for s,k in enumerate(R[:-1]):
        f=F[s]
        for i,c in enumerate(f):W[k][i]+=c
        for t,v in Z[s].items():
            d=R[t]-k
            if not d or R[t]==n:continue
            if not d%2:v=-v
            for i,c in enumerate(f):
                u=v*c
                for j,h in enumerate(Q[d]):F[t][i+j]+=u*h
    for r in range(5,n+1):
        g=[0]*((r-1)//2+1)
        for k,w in enumerate(W[:r]):
            for i,c in enumerate(w):
                u=c if (r-k)%2 else -c
                for j,h in enumerate(Q[r-k-1]):g[i+j]+=u*h
        assert min(g)>0
        yield r,g

def certify(g):
    d=len(g)-1
    # Tropical radii give a separate numerical scale for EACH root.
    a=[log(c) for c in g]; x=[]
    for i in range(d):
        scale=a[i]-a[i+1]; b=[v+j*scale for j,v in enumerate(a)]; m=max(b)
        rr=np.roots([exp(v-m) for v in b[::-1]])
        rr=sorted([abs(z) for z in rr])
        if len(rr)!=d or rr[i]==0:break
        x.append(log(rr[i])+scale)
    if len(x)==d:
        for i,(l,h) in enumerate(zip(x,x[1:])):
            u=(h+l)/2
            # Dyadic approximation to geometric mean without float overflow.
            e=int(u/log(2)); f=exp(u-e*log(2))
            v,w=f.as_integer_ratio()
            if e>=0:v<<=e
            else:w<<=-e
            z=g[-1]; h=1
            for c in g[-2::-1]:
                h*=w; z=-v*z+c*h
            if z*(-1)**(i+1)<=0:break
        else:
            if all(l<h for l,h in zip(x,x[1:])):
                return True,min(h-l for l,h in zip(x,x[1:]))
    p=sp.Poly.from_list(g[::-1],sp.Symbol("t"))
    return sum(m for _,m in p.intervals())==d,0

assert list(gam(fiber(reg("U",0,0),5,reg("U",1,1),2)))==list(gam(reg("A",6,2)))
rng=random.Random(631127)
def piece(r,e):
    k=rng.choice(["P","U","A"])
    m=rng.choice([z for z in range(1,e+1) if e%z==0])
    q=min(2**e+1,r+rng.choice([0,2,100])) if k=="U" else 2**m
    if r==0:return reg("U",0,0),("empty",)
    return reg(k,r,max(q,r) if k=="U" else q),(k,r,q)
start=time.monotonic(); cnt=done=0; best=(10,None)
while done<4000 and time.monotonic()-start<155:
    e=rng.choice([2,4,8,16,24,32])
    b=rng.randint(1,7); M,m=piece(b,e)
    desc=m
    for step in range(rng.choice([1,1,2,2,3])):
        ee=e*rng.choice([1,1,2]); a=rng.randint(1,7)
        if b+a>22:break
        N,p=piece(rng.randint(0,a),ee)
        if rng.random()<.30 and M[0][-1]<=a:
            O,o=piece(rng.randint(1,6),ee)
            M=fiber(M,a,O,2**ee); desc=("fiber",desc,a,o,ee)
        else:
            M=fiber(N,a,M,2**ee); desc=("fiber",p,a,desc,ee)
        b=M[0][-1]; e=ee
        if len(M[0])>160:break
    for r,g in gam(M):
        ok,sep=certify(g)
        if not ok:
            print("COUNTEREXAMPLE:",r,desc,g,flush=True)
            raise SystemExit
        if sep<best[0]:best=(sep,(r,desc))
        cnt+=1
    done+=1
print(done,"punctured-fiber matroids;",cnt,"polynomials certified;",best)
```
