```python
import ctypes as ct
import gc
import subprocess
import tempfile
from collections import Counter
from functools import cache
from itertools import accumulate, groupby
from math import comb, factorial
from pathlib import Path
from time import monotonic
import numpy as np

start = monotonic()
N, S = 15, 72
assert 4**N * factorial(N) < 2**(S-1)
# Even all intermediate numerator sums and order-14 differences fit 255 signed bits.
assert 4**N * factorial(N) * comb(120*120+105+14,14) * 2**14 < 2**255

# Each invocation is self-contained; no files from an earlier turn are needed.
tmp = tempfile.TemporaryDirectory()
src = Path(tmp.name)/"scan.cpp"
lib = Path(tmp.name)/"scan.so"
src.write_text(r'''
#include <algorithm>
#include <vector>
#include <cstdint>
using namespace std;
using I = __int128;
using U = unsigned __int128;
struct W {
    U lo,hi;
    W(long long x=0):lo((U)x),hi(x<0?~U(0):U(0)){}
    W(U a,U b):lo(a),hi(b){}
};
inline W add(W a,W b){ U s=a.lo+b.lo; return W(s,a.hi+b.hi+(s<a.lo)); }
inline W sub(W a,W b){ return W(a.lo-b.lo,a.hi-b.hi-(a.lo<b.lo)); }
inline I add(I a,I b){ I r; if(__builtin_add_overflow(a,b,&r)) throw 1; return r; }
inline I sub(I a,I b){ I r; if(__builtin_sub_overflow(a,b,&r)) throw 1; return r; }
inline int sign(I a){ return (a>0)-(a<0); }
inline int sign(W a){ return a.hi>>127 ? -1 : (a.lo||a.hi); }
template<class T> int scan(const int64_t* A,int D,int B,int64_t* out){
    constexpr int n=15;
    int64_t stat[10]={};
    vector<T> samples[n],v;
    for(int m=1;m<=D+n;++m){
        int L=m*B+D+1, len=L-n;
        v.assign(L,T(0));
        for(int b=0;b<=B;++b)for(int a=0;a<=D;++a){
            int d=(B-b)*m+a;
            v[d]=sub(v[d],T(A[b*(D+1)+a]));
        }
        for(int j=0;j<n;++j)for(int d=1;d<L;++d)v[d]=add(v[d],v[d-1]);
        for(int d=len;d<L;++d)if(sign(v[d]))return -1;
        for(int d=0;d<len/2;++d)if(sign(sub(v[d],v[len-1-d])))return -2;
        for(int d=0;d<len;++d){
            int s=sign(v[d]);
            if(m<=D)++stat[s>0?0:s==0?1:2];
            if(s<0){out[8]=m;out[9]=d;return 1;}
        }
        if(m>D)samples[m-D-1]=v;
    }
    for(int h=0;h<=B;++h){
        auto at=[&](int r,int s){
            int d=h*(D+1+r)+s;
            auto &z=samples[r];
            return d<(int)z.size()-n ? z[d] : T(0);
        };
        T g[n],y[n][n];
        for(int s=0;s<D;++s){
            for(int r=0;r<n;++r)g[r]=at(r,s);
            for(int a=0;a<n;++a){
                ++stat[3]; if(sign(g[0])<0)++stat[4];
                for(int r=0;r<n-a-1;++r)g[r]=sub(g[r+1],g[r]);
            }
        }
        for(int i=0;i<n;++i)for(int j=0;i+j<n;++j)y[i][j]=at(i+j,D+i);
        for(int b=0;b<n;++b){
            for(int i=0;i<n-b;++i)g[i]=y[i][0];
            for(int a=0;a+b<n;++a){
                ++stat[5]; if(sign(g[0])<0)++stat[6];
                for(int i=0;i<n-b-a-1;++i)g[i]=sub(g[i+1],g[i]);
            }
            for(int i=0;i<n-b;++i)for(int j=0;i+j<n-b-1;++j)
                y[i][j]=sub(y[i][j+1],y[i][j]);
        }
    }
    copy(stat,stat+10,out);
    return 0;
}
extern "C" int run(const int64_t* A,int D,int B,int64_t* out){
    try{return scan<I>(A,D,B,out);}
    catch(int){int rc=scan<W>(A,D,B,out);out[7]=1;return rc;}
}
''',encoding="ascii")
subprocess.run(["c++","-O3","-std=c++11","-shared","-fPIC",str(src),"-o",str(lib)],check=True)
run = ct.CDLL(str(lib)).run
ptr = np.ctypeslib.ndpointer(dtype=np.int64,flags="C_CONTIGUOUS")
run.argtypes = [ptr,ct.c_int,ct.c_int,ptr]
run.restype = ct.c_int

@cache
def parts(n,cap=15):
    if not n: return ((),)
    return tuple((i,)+u for i in range(min(n,cap),0,-1) for u in parts(n-i,i))

def dominated(z,mu):
    return all(a<=b for a,b in zip(accumulate(z),accumulate(mu+(0,)*len(z))))

@cache
def cells(mu):
    return tuple((v-j,1+sum(w>=j for w in mu[i+1:]))
                 for i,v in enumerate(mu) for j in range(1,v+1))

@cache
def bounds(mu):
    c=cells(mu)
    return sum(a for a,b in c),sum(b for a,b in c)

@cache
def strips(x,r):
    groups=tuple((u,len(tuple(g))) for u,g in groupby(x))
    def visit(i,k,p):
        if i==len(groups):
            yield p+(1,)*k
        else:
            u,c=groups[i]
            for j in range(min(k,c)+1):
                yield from visit(i+1,k-j,p+(u+1,)*j+(u,)*(c-j))
    return tuple(visit(0,r,()))

@cache
def factors(x,y):
    cols={v for u,v in zip(x+(0,)*(len(y)-len(x)),y) if u!=v}
    f=Counter()
    for i,u in enumerate(x):
        if y[i]!=u: continue
        for j in cols:
            if j>u: continue
            a=u-j
            l=sum(w>=j for w in x[i+1:])
            L=sum(w>=j for w in y[i+1:])
            f[a,L+1]+=1; f[a+1,l]+=1; f[a+1,L]-=1; f[a,l+1]-=1
    return tuple((a,b,k) for (a,b),k in f.items() if k)

class Engine:
    def __init__(self,D,B):
        self.w,self.h=D+1,B+1
        self.T=S*self.w*self.h
        self.mask=(1<<self.T)-1
        self.bias=(self.mask//((1<<S)-1))<<(S-1)
        self.rows={():{():1}}

    def shifts(self,f):
        ops=[]
        for a,b,k in f:
            v=S*(a+self.w*b)
            assert v>0
            if k>0 and v<self.T: ops.extend([-v]*k)
            while k<0 and v<self.T:
                ops.extend([v]*(-k))
                v*=2
        return ops

    def apply(self,x,ops):
        mask=self.mask
        for v in ops:
            if v<0: x=(x-(x<<-v))&mask
            else: x=(x+(x<<v))&mask
        return x

    def P(self,mu):
        if mu in self.rows:return self.rows[mu]
        r=len(mu); x=tuple(u-1 for u in mu if u>1)
        row={}
        for lam,v in self.P(x).items():
            for z in strips(lam,r): row[z]=row.get(z,0)+v
        for y in strips(x,r):
            if y==mu:continue
            assert y<mu
            ops=self.shifts(factors(x,y))
            for z,v in self.P(y).items():
                row[z]=row.get(z,0)-self.apply(v,ops)
        row={z:w for z,v in row.items() if (w:=v&self.mask)}
        assert row[mu]==1
        self.rows[mu]=row
        return row

    def integral(self,mu):
        D,B=bounds(mu)
        zs=[z for z in parts(N) if dominated(z,mu)]
        row=self.P(mu)
        ops=self.shifts((a,b,1) for a,b in cells(mu))
        A=np.empty((len(zs),B+1,D+1),np.int64)
        dt=np.dtype([("lo","<i8"),("hi","u1")])
        for i,z in enumerate(zs):
            v=(self.apply(row.get(z,0),ops)+self.bias)&self.mask
            t=np.frombuffer(v.to_bytes(self.T//8,"little"),dt).reshape(self.h,self.w)[:B+1,:D+1]
            assert np.all(t["hi"]==128-(t["lo"]<0).astype(np.int16))
            A[i]=t["lo"]
        assert zs[0]==mu and np.array_equal(A,-A[:,::-1,::-1])
        diag=np.zeros((B+1,D+1),np.int64); diag[0,0]=1
        for a,b in cells(mu):
            diag[b:,a:]-=diag[:B+1-b,:D+1-a].copy()
        assert np.array_equal(diag,A[0])
        same=np.zeros((len(zs),D+B+1),dtype=object)
        for b in range(B+1):same[:,b:b+D+1]+=A[:,b,:]
        assert not np.any(same[1:])
        return zs,A

def quotient(A,m):
    H,W=A.shape; u=np.zeros((H-1)*m+W,dtype=object)
    for b in range(H):
        d=(H-1-b)*m; u[d:d+W]-=A[b]
    for _ in range(N):u=np.cumsum(u,dtype=object)
    assert not np.any(u[-N:])
    return u[:-N]

sources=[u for u in parts(N) if u[0]>2 and len(u)>1 and u[1]>1]
assert len(sources)==155
total=np.zeros(8,np.int64); done=pairs=settings=0
order=[6,7,3,4,5,8,9,10,11,12,13]
assert set(order)=={u[0] for u in sources}
for width in order:
    group=[u for u in sources if u[0]==width]
    group.sort(key=lambda u:(u not in ((6,4,3,2),(7,4,3,1)),u))
    engine=Engine(max(bounds(u)[0] for u in group),max(bounds(u)[1] for u in group))
    sub=np.zeros(8,np.int64); subpairs=subsettings=0
    for mu in group:
        D,B=bounds(mu); zs,A=engine.integral(mu)
        st=np.zeros(10,np.int64)
        for z,az in zip(zs,A):
            rc=run(az,D,B,st)
            if rc==1:
                m,d=map(int,st[8:])
                print("CANDIDATE mu,k,lambda,d,shift,value",mu,-m,z,d,B*m,quotient(az,m)[d],flush=True)
                raise SystemExit
            assert rc==0,(rc,mu,z)
            sub+=st[:8]
            if st[4] or st[6]:
                print("uncertified tail (not a witness)",mu,z,st[4],st[6],flush=True)
        done+=1; subpairs+=len(zs); subsettings+=D
        if mu in ((6,4,3,2),(7,4,3,1)):
            m=1 if mu[0]==6 else 2
            V=[quotient(az,m) for az in A]
            active=[i for i,v in enumerate(V) if np.any(v)]
            maxima=[i for i in active if not any(j!=i and dominated(zs[i],zs[j]) for j in active)]
            print("priority",mu,"m,shift,targets,zero",m,m*B,len(zs),len(zs)-len(active),
                  "maxima",[(zs[i],int(np.flatnonzero(V[i])[0]),list(V[i][V[i]!=0])) for i in maxima],
                  "all-m stats so far in group",sub.tolist(),flush=True)
    total+=sub; pairs+=subpairs; settings+=subsettings
    print("width",width,"sources,pairs,finite settings",len(group),subpairs,subsettings,
          "finite(+/0/-), fixed(total/-), mixed(total/-), wide",sub.tolist(),
          "elapsed",round(monotonic()-start,1),flush=True)
    del engine
    gc.collect()
print("TOTAL sources,pairs,settings",done,pairs,settings,"stats",total.tolist(),flush=True)
```
