```python
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS","BLIS_NUM_THREADS"):
    os.environ[key]="1"
import ctypes, subprocess, tempfile
from pathlib import Path
from itertools import permutations
from functools import lru_cache
from collections import defaultdict
from math import comb
from time import monotonic
import numpy as np
from scipy.sparse import coo_matrix

cpp=r'''
#include <gmpxx.h>
#include <vector>
#include <utility>
#include <cstdint>
#include <algorithm>
using namespace std;
using Z=mpz_class;
using Q=mpq_class;
using Vec=vector<Z>;
using S=vector<vector<pair<int,long>>>;
Z dotrow(const vector<pair<int,long>>& row,const Vec& v){
    Z s=0;
    for(auto [j,c]:row) if(v[j]!=0){
        if(c>0)mpz_addmul_ui(s.get_mpz_t(),v[j].get_mpz_t(),c);
        else mpz_submul_ui(s.get_mpz_t(),v[j].get_mpz_t(),-c);
    }
    return s;
}
void primitive(Vec& v){
    Z g=0;
    for(auto& x:v)if(x!=0){
        mpz_gcd(g.get_mpz_t(),g.get_mpz_t(),x.get_mpz_t());
        if(g==1)return;
    }
    if(g>1)for(auto& x:v)if(x!=0)mpz_divexact(x.get_mpz_t(),x.get_mpz_t(),g.get_mpz_t());
}
extern "C" int check(int m,int n,int d,const int64_t* a,const int64_t* b,
                      const int32_t* I,const int32_t* J,int32_t* stats){
    S A(m),B(m);
    for(int i=0;i<m;i++)for(int j=0;j<n;j++){
        long x=a[i*n+j],y=b[i*n+j];
        if(x)A[i].emplace_back(j,x);
        if(y)B[i].emplace_back(j,y);
    }
    vector<vector<Q>> M(d,vector<Q>(d));
    for(int i=0;i<d;i++)for(int j=0;j<d;j++)M[i][j]=(long)a[I[i]*n+J[j]];
    vector<Q> diag(d);
    for(int k=0;k<d;k++){
        if(M[k][k]==0)return -1;
        diag[k]=1/M[k][k];
        for(int i=k+1;i<d;i++)if(M[i][k]!=0){
            M[i][k]*=diag[k];
            for(int j=k+1;j<d;j++)if(M[k][j]!=0)M[i][j]-=M[i][k]*M[k][j];
        }
    }
    vector<vector<int>> low(d),up(d);
    for(int i=0;i<d;i++)for(int j=0;j<d;j++)if(M[i][j]!=0){
        if(j<i)low[i].push_back(j);else if(j>i)up[i].push_back(j);
    }
    auto solve=[&](const Vec& rhs,Vec& x){
        vector<Q> y(d);
        for(int i=0;i<d;i++){
            y[i]=-rhs[I[i]];
            for(int j:low[i])if(y[j]!=0)y[i]-=M[i][j]*y[j];
        }
        Z den=1;
        for(int i=d-1;i>=0;i--){
            for(int j:up[i])if(y[j]!=0)y[i]-=M[i][j]*y[j];
            y[i]*=diag[i];
            mpz_lcm(den.get_mpz_t(),den.get_mpz_t(),mpq_denref(y[i].get_mpq_t()));
        }
        for(int i=0;i<d;i++)if(y[i]!=0){
            mpz_divexact(x[J[i]].get_mpz_t(),den.get_mpz_t(),mpq_denref(y[i].get_mpq_t()));
            x[J[i]]*=y[i].get_num();
        }
        return den;
    };
    vector<Vec> U; U.reserve(n);
    vector<int> hp; vector<bool> isp(n);
    for(int i=0;i<d;i++)isp[J[i]]=true;
    auto insert=[&](Vec v){
        primitive(v);
        for(size_t i=0;i<U.size();i++){
            int h=hp[i]; if(v[h]==0)continue;
            Z f=v[h],g=U[i][h],k;
            mpz_gcd(k.get_mpz_t(),f.get_mpz_t(),g.get_mpz_t());
            f/=k;g/=k;
            for(int j=0;j<n;j++){
                if(v[j]!=0)v[j]*=g;
                if(U[i][j]!=0)mpz_submul(v[j].get_mpz_t(),f.get_mpz_t(),U[i][j].get_mpz_t());
            }
            primitive(v);
        }
        int h=0;while(h<n&&v[h]==0)++h;
        if(h==n)return false;
        if(v[h]<0)for(auto& x:v)x=-x;
        hp.push_back(h);U.push_back(move(v));return true;
    };
    Vec rhs(m);
    for(int f=0;f<n;f++)if(!isp[f]){
        for(int i=0;i<m;i++)rhs[i]=(long)a[i*n+f];
        Vec v(n);v[f]=solve(rhs,v);
        for(int i=0;i<m;i++)if(dotrow(A[i],v)!=0)return -2;
        if(!insert(move(v)))return -3;
    }
    stats[0]=U.size();
    for(size_t i=0;i<U.size();i++){
        for(int k=0;k<m;k++)rhs[k]=dotrow(B[k],U[i]);
        Vec v(n);Z den=solve(rhs,v);
        for(int k=0;k<m;k++)if(dotrow(A[k],v)!=-den*rhs[k])return -4;
        insert(move(v));
    }
    stats[1]=U.size();return 0;
}
'''

p=65537
r=(0,0,0,1,2)
per=[z+(3,4) for z in permutations(range(3))]
sign=[(-1)**sum(z[i]>z[j] for i in range(3) for j in range(i+1,3)) for z in per]

@lru_cache(None)
def comp(d,n):
    if n==1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(d-i,n-1))

def bound(d,w):
    if len(w)==1:
        if 0<=d<=w[0]: yield (d,)
        return
    for i in range(max(0,d-sum(w[1:])),min(d,w[0])+1):
        for u in bound(d-i,w[1:]): yield (i,)+u

def wt(k): return tuple(x+3*y for x,y in zip(r,k))
def inc(u,j,d): return u[:j]+(u[j]+d,)+u[j+1:]
def perm(u,z): return tuple(u[i] for i in z)
def good(w,u):
    a=b=0
    for x,y in zip(w,u):
        b+=y
        if b>a: return False
        a+=x-y
    return True

def sparse(entries,shape):
    i,j,v=zip(*entries) if entries else ([],[],[])
    return coo_matrix((np.array(v,np.int64),(i,j)),shape=shape).tocsr()

def matrices(N,t):
    K=(N-3)//3
    mon=[(k,u) for k in comp(K,5) for u in bound(t,wt(k))]
    ix={z:i for i,z in enumerate(mon)}
    hw=[(k,u) for k,u in mon if good(wt(k),u)]
    ent=[]
    for j,(k,u) in enumerate(hw):
        w=wt(k)
        top=[i for i in range(5) for _ in range(w[i]-u[i])]
        bot=[i for i in range(5) for _ in range(u[i])]
        pol={(0,)*5:1}
        for a,b in zip(top,bot):
            f=defaultdict(int)
            for v,c in pol.items():
                f[inc(v,b,1)]+=c
                f[inc(v,a,1)]-=c
            pol={v:c for v,c in f.items() if c}
        ent.extend((ix[k,v],j,c) for v,c in pol.items())
    H=sparse(ent,(len(mon),len(hw)))
    ops=[]; nrows=0
    for s in range(1,K+1):
        d=3*s
        for a in comp(K-s,5):
            w=wt(a)
            for out in bound(t,w+(d,)):
                if not good(w+(d,),out): continue
                v,h=out[:-1],out[-1]
                for j in range(5):
                    c=ix[inc(a,j,s),inc(v,j,h)]
                    z=comb(w[j]-v[j]+d-h,d-h)*comb(v[j]+h,h)
                    ops.append((nrows,c,z,w[j]*z))
                nrows+=1
    A=sparse([(i,j,v) for i,j,v,w in ops],(nrows,len(mon)))
    B=sparse([(i,j,w) for i,j,v,w in ops],A.shape)
    hrows=[ix[z] for z in hw]
    pp=[H[[ix[perm(k,z),perm(u,z)] for k,u in mon],:] for z in per]
    for name,co in [('triv',[1]*6),('sign',sign),
                    ('std',[3*int(z[:3] in ((0,1,2),(1,0,2)))-1 for z in per])]:
        S=sum((v*x for v,x in zip(co,pp)),0).tocsr()
        C=S[hrows,:].tocsc()
        piv={}; keep=[]
        for j in range(C.shape[1]):
            l,h=C.indptr[j:j+2]
            v={int(k):int(c)%p for k,c in zip(C.indices[l:h],C.data[l:h]) if int(c)%p}
            while v:
                k=min(v)
                if k not in piv:
                    c=pow(v[k],-1,p)
                    piv[k]={i:c*w%p for i,w in v.items()}
                    keep.append(j)
                    break
                c=v[k]
                for i,w in piv[k].items():
                    z=(v.get(i,0)-c*w)%p
                    if z: v[i]=z
                    else: v.pop(i,None)
        S=S[:,keep]
        a=(A@S).toarray()
        b=(B@S).toarray()
        z=np.any(a!=0,axis=1)|np.any(b!=0,axis=1)
        yield name,np.ascontiguousarray(a[z]),np.ascontiguousarray(b[z])

def profile(a):
    a=a.copy()%p
    order=np.arange(len(a),dtype=np.int32); J=[]; d=0; det=1
    for j in range(a.shape[1]):
        h=np.flatnonzero(a[d:,j])
        if not len(h): continue
        i=d+h[0]
        if i!=d:
            a[[d,i]]=a[[i,d]]
            order[[d,i]]=order[[i,d]]
        det=det*int(a[d,j])%p
        z=a[d,j:]*pow(int(a[d,j]),-1,p)%p
        h=d+1+np.flatnonzero(a[d+1:,j])
        if len(h): a[h,j:]=(a[h,j:]-a[h,j,None]*z)%p
        J.append(j);d+=1
    return order[:d],np.array(J,dtype=np.int32),det

with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"lift.cpp").write_text(cpp)
    build=subprocess.run(["g++","-O3","-std=c++17","-fPIC","-shared",str(path/"lift.cpp"),
                          "-lgmpxx","-lgmp","-o",str(path/"lift.so")],capture_output=True,text=True)
    if build.returncode:
        print(build.stderr[:4000],flush=True)
        for f in ("/usr/include/gmp.h","/usr/include/gmpxx.h","/usr/include/x86_64-linux-gnu/gmp.h"):
            print(f,Path(f).is_file())
        raise SystemExit(build.returncode)
    lib=ctypes.CDLL(str(path/"lift.so"))
    arr=lambda dt: np.ctypeslib.ndpointer(dt,flags="C_CONTIGUOUS")
    lib.check.argtypes=[ctypes.c_int]*3+[arr(np.int64)]*2+[arr(np.int32)]*3
    for N,target,last in ((15,156,7),(18,108,5)):
        total=0
        for t in range(last+1):
            st=monotonic(); row=[]
            for name,a,b in matrices(N,t):
                I,J,det=profile(a)
                f=a.shape[1]-len(J)
                if not f:
                    row.append((name,0,0));continue
                stats=np.zeros(2,np.int32)
                status=lib.check(*a.shape,len(J),a,b,I,J,stats)
                assert status==0 and stats[0]==f,(N,t,name,status,stats)
                row.append((name,int(stats[0]),int(stats[1])))
                total+=f*(2 if name=="std" else 1)
            print("N,t; (sector,exact classical nullity,exact rational all-row lift-span dimension); cumulative; seconds",
                  N,t,row,total,round(monotonic()-st,2),flush=True)
        assert total==target
```
