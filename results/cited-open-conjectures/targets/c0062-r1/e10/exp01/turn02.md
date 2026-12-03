```python
from pathlib import Path
import ctypes as ct
import pickle, shutil, subprocess, sys, time
import numpy as np

work = Path("/tmp/hl13-fxza7f6w")
sys.path.insert(0, str(work))
from pieri import parts

cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <stdexcept>
#include <string>
#include <vector>
using Z=__int128_t;
using V=std::vector<Z>;
static inline Z add(Z a,Z b) {
    Z c;
    if (__builtin_add_overflow(a,b,&c)) throw std::overflow_error("128-bit addition");
    return c;
}
static inline Z sub(Z a,Z b) {
    Z c;
    if (__builtin_sub_overflow(a,b,&c)) throw std::overflow_error("128-bit subtraction");
    return c;
}
static std::string decimal(Z x) {
    if (x==0) return "0";
    bool neg=x<0;
    __uint128_t y=neg ? -(__uint128_t)x : (__uint128_t)x;
    std::string s;
    while(y){s.push_back('0'+y%10);y/=10;}
    if(neg)s.push_back('-');
    std::reverse(s.begin(),s.end());
    return s;
}
struct Term {int i,j; int64_t b;};
extern "C" int audit(int I,int L,const int64_t *B,int arm,int nm,
                     int64_t *z,char *msg) {
  try {
    constexpr int n=13;
    std::vector<Term> terms;
    for(int i=0;i<=I;i++)for(int j=0;j<=L;j++)
        if(B[i*(L+1)+j])terms.push_back({i,j,B[i*(L+1)+j]});
    ++z[0];
    std::array<V,n> samples;
    for(int k=1;k<=L+n;k++){
        V x(std::max(I*k+L+1,(I+1)*k));
        for(auto e:terms)x[e.i*k+e.j]=add(x[e.i*k+e.j],e.b);
        int D=int(x.size())-1;
        while(D>=0 && !x[D])--D;
        for(int p=0;p<n;p++){
            Z s=0;
            for(int j=0;j<=D;j++){s=add(s,x[j]); x[j]=s;}
        }
        // Thirteen trailing zeros establish exact division; beyond D the quotient is zero.
        for(int j=std::max(0,D-n+1);j<=D;j++)
            if(x[j])throw std::runtime_error("nonzero division remainder, k="+std::to_string(k));
        if(k<=L){
            ++z[1];
            int lo=0, hi=D-n;
            while(lo<=hi && !x[lo])++lo;
            if(hi!=arm*k+nm || hi<0 || x[hi]!=1)++z[13];
            for(int j=lo;j<=hi;j++){
                if(x[j]>0)++z[2];
                else if(!x[j])++z[3];
            }
        }
        for(int j=0;j<=D-n;j++)if(x[j]<0){
            ++z[k<=L?4:12];
            if(!*msg)std::snprintf(msg,500,"actual k=%d d=%d value=%s",k,j,decimal(x[j]).c_str());
        }
        if(k>L)samples[k-L-1]=std::move(x);
    }
    auto record=[&](Z x,bool mixed,int h,int r,int a,int b) {
        ++z[mixed?8:7];
        if(x>0)++z[9];
        if(x<0){
            ++z[10];
            if(!*msg)std::snprintf(msg,500,"Newton mixed=%d h=%d r=%d a=%d b=%d value=%s",
                                  int(mixed),h,r,a,b,decimal(x).c_str());
        }
        if(mixed && h==I && x!=0)++z[11];
    };
    for(int h=0;h<=I;h++){
        for(int r=0;r<L;r++){
            ++z[5];
            std::array<Z,n> x;
            for(int s=0;s<n;s++)x[s]=samples[s][h*(L+1+s)+r];
            for(int a=0;a<n;a++){
                record(x[0],false,h,r,a,0);
                for(int s=0;s<n-1-a;s++)x[s]=sub(x[s+1],x[s]);
            }
        }
        ++z[6];
        Z g[n][n];
        for(int u=0;u<n;u++)for(int v=0;u+v<n;v++)
            g[u][v]=samples[u+v][h*(L+1+u+v)+L+u];
        for(int a=0;a<n;a++){
            std::array<Z,n> x;
            for(int v=0;v<n-a;v++)x[v]=g[0][v];
            for(int b=0;b<n-a;b++){
                record(x[0],true,h,L,a,b);
                for(int v=0;v<n-1-a-b;v++)x[v]=sub(x[v+1],x[v]);
            }
            for(int u=0;u<n-1-a;u++)for(int v=0;u+v<n-1-a;v++)
                g[u][v]=sub(g[u+1][v],g[u][v]);
        }
    }
    return 0;
  }catch(const std::exception &e){std::snprintf(msg,500,"%s",e.what());return 1;}
}
'''
(work/"audit.cpp").write_text(cpp)
compiler=shutil.which("g++") or shutil.which("clang++") or "c++"
subprocess.run([compiler,"-O3","-std=c++17","-fPIC","-shared",str(work/"audit.cpp"),
                "-o",str(work/"audit.so")], check=True)
driver = r'''
from pathlib import Path
import numpy as np, pickle, ctypes as ct, time, sys
work=Path("/tmp/hl13-fxza7f6w")
sys.path.insert(0,str(work))
from pieri import parts
lib=ct.CDLL(str(work/"audit.so"))
ptr=ct.POINTER(ct.c_int64)
lib.audit.argtypes=[ct.c_int,ct.c_int,ptr,ct.c_int,ct.c_int,ptr,ct.POINTER(ct.c_char)]
lib.audit.restype=ct.c_int
P=parts(13)
with (work/"B13.pkl").open("rb") as f: rows=pickle.load(f)
keys=("strict","small quotients","small positives","small internal zeros","small negatives",
      "fixed-r chambers","mixed chambers","fixed-r differences","mixed differences",
      "positive differences","negative differences","nonzero tail differences",
      "large-sample negatives","small top-degree or monicity mismatches")
def run(seconds=215):
    start=time.monotonic()
    for j,l in enumerate(P):
        out=work/("audit13_%03d.pkl"%j)
        if out.exists(): continue
        z=np.zeros(len(keys),dtype=np.int64)
        notes=[]
        bounds=[0,0]
        for m,X in zip(P[:j],rows[l][:j]):
            ii,jj=np.nonzero(X)
            if not len(ii):continue
            I,L=int(ii.max()),int(jj.max())
            bounds=[max(bounds[0],I),max(bounds[1],L)]
            b=np.ascontiguousarray(X[:I+1,:L+1],dtype=np.int64)
            assert np.array_equal(b,X[:I+1,:L+1])
            msg=ct.create_string_buffer(512)
            code=lib.audit(I,L,b.ctypes.data_as(ptr),sum(x*(x-1)//2 for x in l),
                           sum(i*x for i,x in enumerate(m)),z.ctypes.data_as(ptr),msg)
            if code: raise RuntimeError((l,m,msg.value))
            if msg.value:notes.append((l,m,msg.value.decode()))
        with out.open("xb") as f:pickle.dump((z,bounds,notes),f)
        if j%20==0:print("completed source",j,l,"elapsed",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>seconds:break
    z=np.zeros(len(keys),dtype=np.int64)
    allnotes=[]; bounds=[0,0]
    files=sorted(work.glob("audit13_*.pkl"))
    for path in files:
        with path.open("rb") as f: zz,bb,nn=pickle.load(f)
        z+=zz; bounds=list(map(max,bounds,bb)); allnotes+=nn
    print("SOURCES",len(files),"/",len(P),"max (I,L)",bounds)
    print(dict(zip(keys,map(int,z))))
    print("flagged pairs",len(allnotes),"first",allnotes[:5],flush=True)
'''
(work/"driver.py").write_text(driver)
ns={}
exec(driver,ns)
ns["run"]()
```
