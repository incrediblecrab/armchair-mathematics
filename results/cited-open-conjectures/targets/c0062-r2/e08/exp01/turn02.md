```python
from pathlib import Path
import sys, shutil, subprocess, time

work = Path("/home/runner/work/_temp/w/mac15_i3weud18")
assert (work / "a175.npz").is_file()
source = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using std::vector;
using I = int64_t;
constexpr int n=15, r=14;

// Arithmetic in Z/(2^w). Accept a reconstructed quotient only when its
// integer nth backward difference cannot differ from the input by 2^w.
template<class W>
int check(const int32_t *a,int Q,int B,I *st,I *err){
    constexpr int w=8*sizeof(W);
    const W cap=W(1)<<(w-n-2), sign=W(1)<<(w-1);
    vector<vector<W>> tab(r+3);
    vector<W> tmp;
    for(int k=1;k<=B+3+r;++k){
        int D=k*Q+B;
        vector<W>& x=k<B+1?tmp:tab[k-(B+1)];
        x.assign(D+1,0);
        for(int i=0;i<=Q;++i)
            for(int j=0;j<=B;++j) x[k*i+j]+=W(a[i*(B+1)+j]);
        for(int h=0;h<n;++h){
            W sum=0;
            for(W &v:x){sum+=v;v=sum;}
        }
        for(W v:x) if(v>=cap && v<=W(0)-cap) return 1;
        for(int d=std::max(0,D-n+1);d<=D;++d)
            if(x[d]){err[0]=k;err[1]=d;return 2;}
        int first=-1,last=-1,positive=0;
        for(int d=0;d<=D-n;++d){
            if(x[d]&sign){err[0]=k;err[1]=d;return 3;}
            if((k==2 || k==3) && x[d]){
                if(first<0) first=d;
                last=d; ++positive;
            }
        }
        if(k<=B+2) ++st[0];
        if(k==2 || k==3){
            if(first<0){err[0]=k;return 6;}
            int off=k==2?3:6;
            st[off]+=positive;
            st[off+1]+=last-first+1-positive;
            st[off+2]+=(x[first]!=1 || x[last]!=1);
        }
    }
    // With samples of magnitude <cap, mixed differences through order
    // 14 have magnitude <2^14 cap, safely inside the signed range.
    for(int i=0;i<=Q;++i) for(int s=0;s<=B;++s){
        W z[r+1];
        for(int h=0;h<=r;++h) z[h]=tab[2+h][(B+3+h)*i+s];
        for(int h=0;h<=r;++h){
            if(z[0]&sign){err[0]=i;err[1]=s;err[2]=h;return 4;}
            for(int j=0;j<r-h;++j) z[j]=z[j+1]-z[j];
        }
        ++st[1];
    }
    for(int i=0;i<Q;++i){
        W z[r+1][r+1], y[r+1];
        for(int u=0;u<=r;++u) for(int v=0;u+v<=r;++v)
            z[u][v]=tab[u+v][(B+1+u+v)*i+B+u];
        for(int p=0;p<=r;++p){
            for(int v=0;v<=r-p;++v) y[v]=z[0][v];
            for(int h=0;h<=r-p;++h){
                if(y[0]&sign){err[0]=i;err[1]=p;err[2]=h;return 5;}
                for(int v=0;v<r-p-h;++v) y[v]=y[v+1]-y[v];
            }
            for(int u=0;u<r-p;++u) for(int v=0;u+v<r-p;++v)
                z[u][v]=z[u+1][v]-z[u][v];
        }
        ++st[2];
    }
    return 0;
}
extern "C" int certify(const int32_t *a,int Q,int B,I *st,I *err){
    std::fill(st,st+10,0);
    int ret=check<uint64_t>(a,Q,B,st,err);
    if(ret!=1) return ret;
    std::fill(st,st+10,0);
    st[9]=1;
    return check<unsigned __int128>(a,Q,B,st,err);
}
'''
(work/"cert.cpp").write_text(source)
cxx = shutil.which("g++") or shutil.which("clang++")
assert cxx is not None, "No C++ compiler"
subprocess.run([cxx,"-O3","-std=c++17","-shared","-fPIC",str(work/"cert.cpp"),
                "-o",str(work/"cert.so")], check=True)

(work/"run_cert.py").write_text(r'''
from pathlib import Path
import ctypes as ct
import json,time
import numpy as np
from branch import P,target
ROOT=Path(__file__).resolve().parent
cert=ct.CDLL(str(ROOT/"cert.so")).certify
a32=np.ctypeslib.ndpointer(np.int32,2,flags="C_CONTIGUOUS")
a64=np.ctypeslib.ndpointer(np.int64,1,flags="C_CONTIGUOUS")
cert.argtypes=(a32,ct.c_int,ct.c_int,a64,a64)
cert.restype=ct.c_int
def run(seconds=235):
    start=time.monotonic()
    P15=P[15]
    for i,l in enumerate(P15):
        dst=ROOT/("s%03d.json"%i)
        if dst.exists(): continue
        total=np.zeros(10,dtype=np.int64)
        failed=[]
        nnz=pairs=0
        with np.load(ROOT/("a%03d.npz"%i)) as entries:
            assert set(entries.files)=={str(j) for j,m in enumerate(P15) if target(l,m)}
            for j in entries.files:
                a=np.ascontiguousarray(entries[j],dtype=np.int32)
                st=np.zeros(10,dtype=np.int64); err=np.zeros(3,dtype=np.int64)
                ret=cert(a,a.shape[0]-1,a.shape[1]-1,st,err)
                pairs+=1; nnz+=int(np.count_nonzero(a))
                if ret:
                    failed.append([int(j),ret,err.tolist()])
                    if len(failed)==1: print("first flag in row",i,j,ret,err.tolist(),flush=True)
                else:
                    total+=st
        dst.write_text(json.dumps([pairs,nnz,total.tolist(),failed]))
        if i%10==0 or time.monotonic()-start>=seconds:
            print("cert row",i,"entries",pairs,"flags",len(failed),
                  "elapsed",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>=seconds: break
def summary():
    rows=sorted(ROOT.glob("s[0-9][0-9][0-9].json"))
    vals=[json.loads(path.read_text()) for path in rows]
    print("rows, entries, nonzero numerator monomials, flags:",
          len(rows),sum(x[0] for x in vals),sum(x[1] for x in vals),
          sum(len(x[3]) for x in vals))
    print("finite, bands, gaps, positive/hole/non-unit endpoints at k=2 then 3, 128-bit:",
          np.sum([x[2] for x in vals],axis=0).tolist())
''')
sys.path.insert(0,str(work))
import run_cert
run_cert.run(230)
run_cert.summary()
```
