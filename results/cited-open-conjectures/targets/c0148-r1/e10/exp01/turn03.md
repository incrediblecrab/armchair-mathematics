```python
import ctypes as ct
import math
import pathlib
import subprocess
import tempfile
import time
from collections import Counter
from functools import cache

import numpy as np
import sympy as sp

# Self-contained: no files from preceding runs are needed.
start = time.monotonic()
tmp = tempfile.TemporaryDirectory(prefix="w14-")
root = pathlib.Path(tmp.name)
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using U=uint32_t;
using V=uint64_t;
using I=__int128;
constexpr int K=16, N=14;

template<U p>
void rec(int points,int rows,int nu,const int* u,const int* g,const int* lower,
         const U* factors,U* out) {
    std::vector<U> memo(rows*K);
    std::vector<V> acc(140*K);
    for(int x=0;x<points;x+=K) {
        std::fill_n(memo.data(),K,1);
        for(int z=0;z<nu;z++) {
            const int* t=u+9*z;
            int base=t[0],H=t[1],prev=t[2];
            std::fill_n(acc.data(),H*K,0);
            for(int j=t[3];j<t[4];j++){
                V* a=acc.data()+g[2*j]*K;
                const U* b=memo.data()+(prev+g[2*j+1])*K;
                for(int k=0;k<K;k++) a[k]+=b[k];
            }
            for(int j=t[5];j<t[6];j++){
                const int* e=lower+3*j;
                const U* b=memo.data()+e[0]*K;
                const U* f=factors+e[2]*points+x;
                for(int i=0;i<e[1];i++) for(int k=0;k<K;k++)
                    acc[i*K+k]+=V(p-f[k])*b[i*K+k];
                if((j-t[5])%12==11)
                    for(int i=0;i<H*K;i++) acc[i]%=p;
            }
            U* dst=memo.data()+base*K;
            for(int i=0;i<H*K;i++) dst[i]=acc[i]%p;
            if(t[7]>=0) {
                const U* f=factors+t[8]*points+x;
                for(int i=0;i<H;i++) for(int k=0;k<K;k++)
                    out[(t[7]+i)*points+x+k]=V(dst[i*K+k])*f[k]%p;
            }
        }
    }
}
extern "C" void recon(int p,int points,int rows,int nu,const int* u,const int* g,
                      const int* lower,const U* f,U* out) {
    if(p==998244353) rec<998244353>(points,rows,nu,u,g,lower,f,out);
    else if(p==1004535809) rec<1004535809>(points,rows,nu,u,g,lower,f,out);
    else rec<985661441>(points,rows,nu,u,g,lower,f,out);
}
extern "C" int cert(int D,int B,const int64_t* c,int64_t* count,int* loc) {
    // All operations depending on coefficient magnitudes are overflow-checked.
    std::vector<I> fixed((B+1)*D*N), mixed((B+1)*N*N);
    for(int m=1;m<=D+N;m++){
        int E=D+B*m, M=E-N;
        std::vector<I> v(E+1);
        for(int a=0;a<=D;a++) for(int b=0;b<=B;b++)
            v[a+(B-b)*m]+=c[a*(B+1)+b]; // at most (D+1)(B+1) int64 terms
        for(int r=0;r<N;r++){
            I s=0;
            for(auto& x:v){
                if(__builtin_add_overflow(s,x,&s)) return 9;
                x=s;
            }
        }
        loc[0]=m;
        for(int d=M+1;d<=E;d++) if(v[d]) { loc[1]=d; return 1; }
        for(int d=0;d<=M;d++){
            if(v[d]<0) { loc[1]=d; return 2; }
            if(m<=D) ++count[v[d]==0];
        }
        if(m>D){
            int r=m-D-1;
            for(int h=0;h<=B;h++){
                for(int s=0;s<D;s++){
                    int d=h*m+s;
                    fixed[(h*D+s)*N+r]=d<=M?v[d]:0;
                }
                for(int i=0;i<=r;i++){
                    int d=h*m+D+i;
                    mixed[(h*N+i)*N+(r-i)]=d<=M?v[d]:0;
                }
            }
        }
    }
    for(int h=0;h<=B;h++){
        loc[0]=h;
        for(int s=0;s<D;s++){
            I* f=fixed.data()+(h*D+s)*N;
            for(int r=0;r<N;r++){
                if(f[0]<0){loc[1]=s;loc[2]=r;return 3;}
                ++count[2+(f[0]==0)];
                for(int j=0;j<N-r-1;j++)
                    if(__builtin_sub_overflow(f[j+1],f[j],f+j)) return 9;
            }
        }
        I t[N][N];
        for(int i=0;i<N;i++){
            I* f=mixed.data()+(h*N+i)*N;
            for(int b=0;b<N-i;b++){
                t[b][i]=f[0];
                for(int j=0;j<N-i-b-1;j++)
                    if(__builtin_sub_overflow(f[j+1],f[j],f+j)) return 9;
            }
        }
        for(int b=0;b<N;b++){
            I* f=t[b];
            for(int a=0;a<N-b;a++){
                if(f[0]<0){loc[1]=a;loc[2]=b;return 4;}
                ++count[4+(f[0]==0)];
                for(int i=0;i<N-b-a-1;i++)
                    if(__builtin_sub_overflow(f[i+1],f[i],f+i)) return 9;
            }
        }
    }
    return 0;
}
'''
(root/"fast.cpp").write_text(cpp)
subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",str(root/"fast.cpp"),
                "-o",str(root/"fast.so")], check=True)
lib = ct.CDLL(str(root/"fast.so"))
ptr = ct.c_void_p
lib.recon.argtypes = [ct.c_int]*4+[ptr]*5
lib.recon.restype = None
lib.cert.argtypes = [ct.c_int]*2+[ptr]*3
lib.cert.restype = ct.c_int

n = 14
primes = [998244353,1004535809,985661441]
bound = 2**n*math.factorial(n)**2
assert all(sp.isprime(p) and (p-1)%128==0 for p in primes)
assert math.prod(primes)>2*bound

@cache
def parts(n,cap):
    if not n: return [()]
    return [(a,)+v for a in range(1,min(n,cap)+1) for v in parts(n-a,a)]
P = [parts(i,i) for i in range(n+1)]
assert all(v==sorted(v) for v in P)
idx = {v:i for layer in P for i,v in enumerate(layer)}
sources = [v for v in P[n] if v[0]>2 and len(v)>1 and v[1]>1]
assert len(sources)==115 and len(P[n])<=140

@cache
def cells(v):
    return {(i,j):(a-j,sum(x>=j for x in v[i+1:]))
            for i,a in enumerate(v) for j in range(1,a+1)}
def DB(v):
    return sum(a for a,l in cells(v).values()),sum(l+1 for a,l in cells(v).values())
def grid(v):
    return tuple(1<<d.bit_length() for d in DB(v))
@cache
def vertical(v,r):
    return [u for u in P[sum(v)+r] if len(u)>=len(v) and
            all(a-(v[i] if i<len(v) else 0) in (0,1) for i,a in enumerate(u))]
@cache
def weight(v,u):
    rows = {i for i,a in enumerate(u) if i>=len(v) or a!=v[i]}
    cols = {u[i] for i in rows}
    c = Counter()
    for (i,j),(a,l) in cells(v).items():
        if i not in rows and j in cols:
            A,L = cells(u)[i,j]
            c[A,L+1]+=1; c[A+1,L]-=1
            c[a,l+1]-=1; c[a+1,l]+=1
    return tuple(sorted((a,b,1 if e>0 else -1)
                        for (a,b),e in c.items() for _ in range(abs(e))))
@cache
def rule(u):
    r=len(u)
    v=tuple(a-1 for a in u if a>1)
    pool=vertical(v,r)
    assert pool[-1]==u and not weight(v,u)
    lower=[(w,weight(v,w)) for w in pool[:-1]]
    gathers=[(idx[t],j) for j,rho in enumerate(P[sum(v)][:idx[v]+1])
             for t in vertical(rho,r)]
    assert max(h for h,j in gathers)<=idx[u]
    return v,lower,gathers

def plan(selected):
    need={()}
    def add(u):
        if u not in need:
            need.add(u)
            v,lower,_=rule(u)
            add(v)
            for w,_ in lower: add(w)
    for u in selected: add(u)
    need=sorted(need,key=lambda u:(sum(u),idx[u]))
    factors={}
    def fid(f):
        return factors.setdefault(f,len(factors))
    base,obase={},{}
    rows=outrows=0
    ops=[];g=[];edges=[]
    for u in need:
        H=idx[u]+1
        base[u]=rows
        rows+=H
        if not u: continue
        v,lower,gathers=rule(u)
        j0,k0=len(g),len(edges)
        g.extend(gathers)
        edges.extend((base[w],idx[w]+1,fid(ff)) for w,ff in lower)
        o,f=-1,0
        if u in selected:
            obase[u]=o=outrows; outrows+=H
            f=fid(tuple(sorted((a,l+1,1) for a,l in cells(u).values())))
        ops.append((base[u],H,base[v],j0,len(g),k0,len(edges),o,f))
    arrays=[np.array(x,np.int32) for x in (ops,g,edges)]
    return rows,outrows,obase,list(factors),arrays

def inverse(F,axis,N,p,g,scale):
    bits=N.bit_length()-1
    rev=[int(f'{i:0{bits}b}'[::-1],2) for i in range(N)]
    V=np.ascontiguousarray(np.moveaxis(F,axis,-1)[...,rev],dtype=np.uint64)
    size=2
    while size<=N:
        h=size//2; w=pow(g,-((p-1)//size),p)
        z=np.array([pow(w,i,p) for i in range(h)],np.uint64)
        U=V.reshape(-1,N//size,size)
        a=U[:,:,:h].copy(); b=U[:,:,h:]*z%p
        U[:,:,:h]=(a+b)%p; U[:,:,h:]=(a+p-b)%p
        size*=2
    norm=np.array([pow(N,-1,p)*pow(g,-scale*i,p)%p for i in range(N)],np.uint64)
    return np.moveaxis(V*norm%p,-1,axis)

def reconstruct(S,Q,T,p,prep):
    rows,outrows,obase,keys,arr=prep
    g=int(sp.primitive_root(p))
    L=max(Q,T); w=pow(g,(p-1)//L,p)
    roots=[pow(w,j,p) for j in range(L)]
    iq,it=np.divmod(np.arange(Q*T),T)
    @cache
    def factor(a,b,sgn):
        x=pow(g,a+37*b,p)
        f=[(1-x*y)%p for y in roots]
        assert all(f)
        if sgn<0: f=[pow(y,-1,p) for y in f]
        return np.array(f,np.uint64)[(a*iq*(L//Q)+b*it*(L//T))%L]
    ff=np.empty((len(keys),Q*T),np.uint32)
    for j,key in enumerate(keys):
        f=np.ones(Q*T,np.uint64)
        for k in key: f=f*factor(*k)%p
        ff[j]=f
    factor.cache_clear()
    out=np.empty((outrows,Q*T),np.uint32)
    lib.recon(p,Q*T,rows,len(arr[0]),*[a.ctypes.data for a in (*arr,ff,out)])
    del ff
    data={}
    for u in S:
        D,B=DB(u)
        z=out[obase[u]:obase[u]+idx[u]+1].reshape(-1,Q,T)
        z=inverse(inverse(z,1,Q,p,g,1),2,T,p,g,37)
        assert not z[:,D+1:,:].any() and not z[:,:,B+1:].any()
        data[u]=z[:,:D+1,:B+1].astype(np.uint32)
    return data

def lift(rs):
    p,r,s=primes
    a,y,z=[x.astype(np.int64) for x in rs]
    a=(a+p//2)%p-p//2
    if np.array_equal(a%r,y) and np.array_equal(a%s,z): return a
    a+=p*((y-a)*pow(p,-1,r)%r)
    a=(a+p*r//2)%(p*r)-p*r//2
    if np.array_equal(a%s,z): return a
    M=p*r*s
    a=a.astype(object)+((z-a%s)*pow(p*r,-1,s)%s).astype(object)*(p*r)
    a=(a+M//2)%M-M//2
    assert np.max(np.abs(a))<=np.iinfo(np.int64).max
    return a.astype(np.int64)

def dominates(u,v):
    return all(sum(u[:i])>=sum(v[:i]) for i in range(1,n+1))
def check_source(u,c):
    D,B=DB(u)
    assert np.array_equal(c,c[:,::-1,::-1])
    diag=np.zeros((D+1,B+1),np.int64); diag[0,0]=1
    for a,l in cells(u).values():
        b=l+1
        diag[a:,b:]-=diag[:D+1-a,:B+1-b].copy()
    assert np.array_equal(c[-1],diag)
    counts=np.zeros(6,np.int64); loc=np.zeros(4,np.int32)
    nt=0
    for t,coef in zip(P[n],c):
        if not dominates(u,t):
            assert not coef.any()
            continue
        nt+=1
        coef=np.ascontiguousarray(coef)
        code=lib.cert(D,B,coef.ctypes.data,counts.ctypes.data,loc.ctypes.data)
        if code:
            print("EXCEPTION",code,"mu",u,"lambda",t,"location",loc.tolist(),
                  "nonzero generic terms",[(int(a),int(b),int(coef[a,b]))
                                            for a,b in zip(*np.nonzero(coef))],flush=True)
            raise RuntimeError({1:"remainder",2:"actual negative",3:"fixed difference",
                                4:"mixed difference",9:"overflow"}[code])
    assert sum(counts[2:4])==nt*(B+1)*D*n
    assert sum(counts[4:6])==nt*(B+1)*n*(n+1)//2
    return nt,counts

batches=[
    (32,32,[u for u in sources if grid(u)==(32,32)]),
    (32,64,[u for u in sources if grid(u)[1]==64]),
    (8,128,[u for u in sources if grid(u)[1]==128]),
    (128,32,[u for u in sources if grid(u)[1]==32 and grid(u)[0]>32]),
]
assert sorted(u for Q,T,S in batches for u in S)==sorted(sources)
total=np.zeros(6,np.int64); done=pairs=targets=0
print("CRT",math.prod(primes),"twice bound",2*bound,flush=True)
for Q,T,S in batches:
    prep=plan(set(S))
    print("BATCH",Q,T,len(S),flush=True)
    data=[]
    for p in primes:
        data.append(reconstruct(S,Q,T,p,prep))
        print("reconstructed",p,"elapsed",round(time.monotonic()-start,1),flush=True)
    for u in S:
        nt,counts=check_source(u,lift([r.pop(u) for r in data]))
        total+=counts; done+=1; pairs+=DB(u)[0]; targets+=nt
        if done%10==0 or u==S[-1]:
            print("CERTIFIED",done,"finite pairs",pairs,"dominated pairs",targets,
                  "counts",total.tolist(),"elapsed",round(time.monotonic()-start,1),flush=True)
assert done==115
print("ALL PASS; counts are finite positive/zero, fixed positive/zero, mixed positive/zero",
      total.tolist(),flush=True)
tmp.cleanup()
```
