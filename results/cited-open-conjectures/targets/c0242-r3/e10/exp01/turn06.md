```python
from math import comb, isqrt, log2
from itertools import groupby
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
import ctypes as C
import shutil
import subprocess
import numpy as np
from sympy import Matrix

n, mid = 8278, 4139
start = monotonic()
def interval(a, b):
    return ((1 << (b-a+1))-1) << a if a <= b else 0
def positions(s):
    while s:
        bit = s & -s
        yield bit.bit_length()-1
        s ^= bit
def runs(s):
    return [(g[0], g[-1]) for _, it in groupby(enumerate(positions(s)), lambda z:z[1]-z[0])
            for g in [[v for _, v in it]]]

free = interval(490,2068) | interval(2072,3906)
assert free.bit_count() == 3414
bands = {}
for p in range(n//3+1, n):
    if any(p%d == 0 for d in range(2,isqrt(p)+1)):
        continue
    a,h = divmod(n,p)
    if h >= 3:
        bands[p] = sum(interval(b*p,min(mid-1,b*p+h)) for b in range(a+1))

# Enumerate the ternary pair sums in a modular kernel lattice. Rounded
# Gram-Schmidt coefficients below are used ONLY with outward error bounds.
src = r'''
#include <stdint.h>
#include <math.h>
#include <stdlib.h>
typedef int64_t I;
#define N 80
#define Q 4096
#define R 1024
static int m,stop;
static I basis[N*N],mu[N*N],w[N],off[N],z[N],out[N],nodes,sol,limit;
static I flo(I a,I b){return a>=0?a/b:-1-((-1-a)/b);}
static I root(I a){
    I t=(I)sqrt((double)a);
    while((t+1)*(t+1)<=a)++t;
    while(t*t>a)--t;
    return t;
}
static void walk(int j,I budget,I mag){
    if(stop)return;
    if(++nodes>limit){stop=1;return;}
    if(j<0){
        I s[N];
        for(int k=0;k<m;k++){
            I v=0;
            for(int i=0;i<m;i++)v+=z[i]*basis[i*m+k];
            if(v<0 || v>2)return;
            s[k]=v;
        }
        ++sol;
        for(int k=0;k<m;k++)if(s[k])out[k]=1;
        return;
    }
    I err=(mag+2)/2, r=root(budget/w[j])+err;
    I lo=-flo(r+off[j],Q), hi=flo(r-off[j],Q);
    for(I u=lo; u<=hi && !stop; ++u){
        if(mag+llabs(u)>1000000000){stop=2;return;}
        I t=llabs(u*Q+off[j])-err;
        if(t<0)t=0;
        I cost=w[j]*t*t;
        if(cost>budget)continue;
        z[j]=u;
        if(u)for(int i=0;i<j;i++)off[i]+=u*mu[j*m+i];
        walk(j-1,budget-cost,mag+llabs(u));
        if(u)for(int i=0;i<j;i++)off[i]-=u*mu[j*m+i];
    }
}
int search(int size,I *B,I *M,I *W,I *T,I cap,I *result){
    m=size;stop=0;nodes=sol=0;limit=cap;
    for(int i=0;i<m*m;i++){basis[i]=B[i];mu[i]=M[i];}
    for(int i=0;i<m;i++){w[i]=W[i];off[i]=-T[i];out[i]=z[i]=0;}
    walk(m-1,(I)m*R*Q*Q,0);
    for(int i=0;i<m;i++)result[i]=out[i];
    result[m]=nodes;result[m+1]=sol;
    return stop;
}
'''
tmp = TemporaryDirectory()
path = Path(tmp.name)
compiler = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
assert compiler, "no native C compiler"
(path/"proj.c").write_text(src)
subprocess.run([compiler,"-O3","-std=c99","-shared","-fPIC",str(path/"proj.c"),
                "-o",str(path/"proj.so"),"-lm"], check=True)
native = C.CDLL(str(path/"proj.so")).search
ptr = np.ctypeslib.ndpointer(np.int64, flags="C_CONTIGUOUS")
native.argtypes = [C.c_int,ptr,ptr,ptr,ptr,C.c_int64,ptr]
native.restype = C.c_int

def rows(p, ks):
    a,h=divmod(n,p)
    w=[]
    for k in ks:
        b,u=divmod(k,p)
        w.append((-1)**k*comb(a,b)*comb(h,u)%p if u<=h else 0)
    return [[c*pow(n-2*k,j,p)%p for c,k in zip(w,ks)] for j in range(4)]

def small(p, s):
    ks=list(positions(s))
    cols=list(zip(*rows(p,ks)))
    m=len(ks)
    t=np.zeros((4,1<<m),np.int16)
    for i,col in enumerate(cols):
        h=1<<i
        t[:,h:2*h]=(t[:,:h]+np.array(col,dtype=np.int16)[:,None])%p
    def pack(t):
        k=t[0].astype(np.int64)
        for j in range(1,4):
            k=k*p+t[j]
        return k
    k=pack(t)
    for j in (0,2):
        t[j]=(-t[j])%p
    good=np.flatnonzero(np.isin(pack(t),k,kind="sort"))
    assert good.size and good[0]==0
    mask=int(np.bitwise_or.reduce(good))
    return sum(1<<ks[i] for i in positions(mask)), len(good)

def project(s, ps):
    ks=list(positions(s))
    m=len(ks)
    B=[[int(i==j) for j in range(m)] for i in range(m)]
    index=1
    eq=[]
    for p in ps:
        rr=rows(p,ks)
        for row in (rr[0],rr[2]):
            eq.append((p,row))
            v=[sum(x*y for x,y in zip(b,row))%p for b in B]
            if not any(v):
                continue
            t=min((i for i in range(m) if v[i]),key=lambda i:sum(x*x for x in B[i]))
            piv=B[t]
            inv=pow(v[t],-1,p)
            for i in range(m):
                if i!=t and v[i]:
                    z=(v[i]*inv+p//2)%p-p//2
                    B[i]=[x-z*y for x,y in zip(B[i],piv)]
            B[t]=[p*x for x in piv]
            index*=p
    B=Matrix(sorted(B,key=lambda b:sum(x*x for x in b))).lll().tolist()
    B=[[int(x) for x in b] for b in B]
    assert all(sum(x*y for x,y in zip(b,row))%p==0 for p,row in eq for b in B)
    V=B+[[1]*m]
    G=[[sum(x*y for x,y in zip(v,w)) for w in V[:i+1]] for i,v in enumerate(V)]
    det=[1]
    for j in range(m):
        d=G[j][j]
        assert d>0
        for i in range(j+1,m+1):
            c=G[i][j]
            for h in range(j+1,i+1):
                G[i][h]=(d*G[i][h]-c*G[h][j])//det[-1]
        det.append(d)
    assert det[-1]==index**2
    def scaled(i,j):
        d=det[j+1]
        return (4096*G[i][j]+d//2)//d
    mu=[[scaled(i,j) if j<i else 0 for j in range(m)] for i in range(m)]
    target=[scaled(m,j) for j in range(m)]
    weight=[1024*det[j+1]//det[j] for j in range(m)]
    assert max(map(abs,target))<10**8 and max(abs(x) for b in mu for x in b)<10**8
    assert max(abs(x) for b in B for x in b)<10**6
    if not min(weight)>0:
        return None,0,0
    out=np.zeros(m+2,np.int64)
    code=native(m,*(np.array(v,dtype=np.int64) for v in (B,mu,weight,target)),
                140_000_000,out)
    if code:
        return None,int(out[m]),int(out[m+1])
    assert out[m+1]>=1
    return sum(1<<k for k,x in zip(ks,out[:m]) if x),int(out[m]),int(out[m+1])

bad=set()
steps=0
while monotonic()-start<225:
    active={p:s for p,b in bands.items() if 0<(s:=b&free).bit_count()<=62}
    fast=[(s.bit_count(),-p,s) for p,s in active.items()
          if s.bit_count()<=20 and (s,(p,)) not in bad]
    if fast:
        m,neg,s=min(fast)
        ps=(-neg,)
        kept,count=small(-neg,s)
        nodes=0
    else:
        opts=[]
        for s in set(active.values()):
            m=s.bit_count()
            ps=tuple(sorted((p for p,t in active.items() if not t&~s),reverse=True))
            bits=sum(min(2,active[p].bit_count())*log2(p) for p in ps)
            if bits>=1.55*m and (s,ps) not in bad:
                opts.append((m,-bits,s,ps))
        if not opts:
            break
        m,_,s,ps=min(opts)
        kept,nodes,count=project(s,ps)
    if kept is None or kept==s:
        bad.add((s,ps))
    if kept is None:
        print("deferred",ps,m,"nodes",nodes,flush=True)
        continue
    assert not kept&~s
    free &= ~(s ^ kept)
    steps+=1
    if nodes or steps%15==0:
        print("join",ps,"pairs",m,"nodes",nodes,"matches",count,
              "removed",(s^kept).bit_count(),"left",free.bit_count(),flush=True)
print("remaining",free.bit_count(),"inclusive intervals",runs(free))
print("next",sorted((s.bit_count(),p) for p,b in bands.items() if (s:=b&free))[:14])
tmp.cleanup()
```
