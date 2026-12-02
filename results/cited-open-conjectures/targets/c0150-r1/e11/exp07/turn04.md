```python
import ctypes, os, shutil, subprocess, tempfile, time
from functools import lru_cache
from collections import defaultdict, Counter
from math import gcd, factorial
import numpy as np
import networkx as nx

# LLL on the congruence lattice with basis [pI 0; C I]. Only candidate
# generation uses floating point; both kernel tests below are over Z.
src = r"""
#include <math.h>
#include <stdlib.h>
#include <stdint.h>
int reduce(int n,int r,int p,int64_t *a) {
    double *mu=calloc(n*n,sizeof(double)),*B=calloc(n,sizeof(double));
    if(!mu||!B) abort();
    for(int i=0;i<n;++i){
        mu[i*n+i]=1; B[i]=i<r?(double)p*p:1.;
        if(i>=r)for(int j=0;j<r;++j)mu[i*n+j]=(double)a[i*n+j]/p;
    }
    int k=1,steps=0;
    while(k<n && ++steps<1000000){
        for(int j=k-1;j>=0;--j){
            double x=mu[k*n+j];
            if(fabs(x)<=0.50000001)continue;
            int64_t t=llround(x);
            for(int i=0;i<n;++i)a[k*n+i]-=t*a[j*n+i];
            for(int i=0;i<j;++i)mu[k*n+i]-=t*mu[j*n+i];
            mu[k*n+j]-=t;
        }
        double x=mu[k*n+k-1], alpha=B[k]+x*x*B[k-1];
        if(alpha>=0.985*B[k-1]){++k;continue;}
        double y=x*B[k-1]/alpha;
        B[k]=B[k]*(B[k-1]/alpha); B[k-1]=alpha; mu[k*n+k-1]=y;
        for(int j=0;j<n;++j){
            int64_t t=a[k*n+j]; a[k*n+j]=a[(k-1)*n+j];a[(k-1)*n+j]=t;
        }
        for(int j=0;j<k-1;++j){
            double t=mu[k*n+j];mu[k*n+j]=mu[(k-1)*n+j];mu[(k-1)*n+j]=t;
        }
        for(int i=k+1;i<n;++i){
            double t=mu[i*n+k];mu[i*n+k]=mu[i*n+k-1]-x*t;
            mu[i*n+k-1]=t+y*mu[i*n+k];
        }
        if(k>1)--k;
    }
    free(mu);free(B);return steps;
}
"""
td = tempfile.TemporaryDirectory()
cf,so = (os.path.join(td.name,f) for f in ("reduce.c","reduce.so"))
with open(cf,"w") as f: f.write(src)
cc=shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
subprocess.run([cc,"-O3","-shared","-fPIC",cf,"-lm","-o",so],check=True)
lib=ctypes.CDLL(so)
lib.reduce.argtypes=[ctypes.c_int]*3+[np.ctypeslib.ndpointer(np.int64,flags="C_CONTIGUOUS")]

def parts(n,lo=1):
    if n==0: yield ()
    for j in range(lo,n+1):
        for t in parts(n-j,j): yield (j,)+t

def rooted(G,v,par):
    return tuple(sorted(rooted(G,w,v) for w in G[v] if w!=par))

def opened(R):
    a={1:1}
    for child in R:
        b={}
        for u,x in a.items():
            for v,y in attach(child):
                k=u+v
                b[k]=b.get(k,0)+x*y
        a=b
    return a

@lru_cache(maxsize=2048)
def attach(R):
    b={}
    for k,x in opened(R).items():
        j=k&15
        h=k-j+(1<<(4*j))
        b[k]=b.get(k,0)+x
        b[h]=b.get(h,0)+x
    return tuple(b.items())

def matrices(s):
    P=list(parts(s))
    col={sum(1<<(4*j) for j in t):i for i,t in enumerate(P)}
    D=[1]
    for j in range(1,s+1):
        D=[x-y for x,y in zip(D+[0]*j,[0]*j+D)]
    deg=s*(s-1)//2
    B=[]
    for t in P:
        a=D.copy()
        for j in t:
            for k in range(j,len(a)): a[k]+=a[k-j]
        assert not any(a[deg+1:])
        B.append(a[:deg+1])
    B=np.array(B,dtype=np.int64)
    assert int(np.abs(B).max())*2**(s-1)<2**60
    signs=np.array([(-1)**(s-len(t)) for t in P])
    rows,inv=[],[]
    for G in nx.nonisomorphic_trees(s):
        a=np.zeros(len(P),dtype=np.int64)
        for k,x in opened(rooted(G,0,-1)).items():
            j=k&15
            a[col[k-j+(1<<(4*j))]]+=x
        rows.append(a*signs)
        ds=tuple(sorted(d for _,d in G.degree() if d>2))
        L=sum(d==1 for _,d in G.degree())
        core=G.subgraph([v for v,d in G.degree() if d>1])
        centers=nx.center(core)
        ck=min(rooted(core,v,-1) for v in centers)
        inv.append((L,ds,ck,nx.diameter(G),max(ds,default=2)))
    X=np.array(rows)
    N=X@B
    assert np.all(N.sum(axis=1)==factorial(s))
    return P,X,N,inv

def lattice(ids,N,X,hashX,out,p):
    ids=np.asarray(ids,dtype=int)
    n=len(ids)
    M=np.ascontiguousarray(np.vstack((N[ids].T,hashX[ids]))%p)
    r,piv=0,[]
    for j in range(n):
        nz=np.flatnonzero(M[r:-1,j])
        if not len(nz): continue
        i=r+int(nz[0])
        M[[i,r]]=M[[r,i]]
        row=M[r]*pow(int(M[r,j]),-1,p)%p
        factors=M[:,j].copy()
        factors[r]=0
        M=(M-factors[:,None]*row)%p
        M[r]=row
        piv.append(j)
        r+=1
    if not np.any(M[-1]): return 0
    free=np.setdiff1d(np.arange(n),piv)
    ids=ids[np.r_[piv,free]]
    A=np.eye(n,dtype=np.int64)
    A[:r]*=p
    A[r:,:r]=(-M[:r,free].T+p//2)%p-p//2
    lib.reduce(n,r,p,A)
    for d in A:
        if np.max(np.abs(d))>10000 or int(d.sum())!=0: continue
        ii=np.flatnonzero(d)
        vals=d[ii].astype(object)
        if np.any(vals@N[ids[ii]]) or not np.any(vals@X[ids[ii]]):continue
        rel=sorted((int(ids[j]),int(d[j])) for j in ii)
        g=gcd(*(a for _,a in rel))*(1 if rel[0][1]>0 else -1)
        out.add(tuple((j,a//g) for j,a in rel))
    return 1

for s in range(12,16):
    P,X,N,inv=matrices(s)
    groups=defaultdict(list)
    for i,(L,ds,ck,diam,mx) in enumerate(inv):
        for j,key in enumerate((L,ds,ck,diam,mx,(L,diam),(ds,diam),(L,mx),(ck,ds))):
            groups[j,key].append(i)
    rng=np.random.default_rng(s)
    sets=sorted({tuple(v) for v in groups.values() if len(v)>=12},key=lambda a:(len(a),a))
    sets.append(tuple(range(len(X))))
    # Include uniform samples and blocks inside a fixed leaf-count class.
    start=time.monotonic()
    out=set()
    calls=0
    p=1000003
    h=X@rng.integers(1,p,X.shape[1])%p
    seen=set()
    for trial in range(20):
        if time.monotonic()-start>48:break
        cap=(72,92,54,112)[trial%4]
        order=[len(sets)-1]+list(rng.permutation(len(sets)-1))
        for ix in order:
            a=sets[ix]
            if len(a)<=cap:
                if a in seen:continue
                seen.add(a)
                ids=list(a)
            else:
                ids=rng.choice(a,cap,replace=False)
            calls+=lattice(ids,N,X,h,out,p)
            if time.monotonic()-start>48:break
    mass=lambda d:sum(v for _,v in d if v>0)
    ordered=sorted(out,key=lambda d:(mass(d),len(d),d))
    leaves=np.array([v[0]-1 for v in inv])
    def ob(d):
        ii,dd=map(list,zip(*d))
        return (np.array(dd,dtype=object)*leaves[ii])@N[ii]
    clean=[d for d in ordered if not np.any(ob(d))]
    print("s, reduced lattices, exact trades, masses:counts, next-layer zero:",
          s,calls,len(out),sorted(Counter(map(mass,out)).items())[:12],len(clean),flush=True)
    for d in dict.fromkeys(ordered[:2]+clean[:2]):
        ii,dd=map(list,zip(*d))
        diff=np.array(dd,dtype=object)@X[ii]
        j=int(np.flatnonzero(diff)[0])
        print("m",mass(d),"terms",d,"X witness",P[j],int(diff[j]),
              "next-layer zero",not np.any(ob(d)),flush=True)
td.cleanup()
```
