```python
from pathlib import Path
import sys, subprocess, ctypes, time
work=Path("/tmp/g115_rfvab2zy")
if str(work) not in sys.path: sys.path.insert(0,str(work))
import slots
(work/"rank.cpp").write_text(r'''
#include <algorithm>
#include <vector>
#include <numeric>
#include <cstdint>
using namespace std;
struct Cell {int i; unsigned a;};
static const unsigned p=65537;
static unsigned mul(unsigned a,unsigned b) {return uint64_t(a)*b%p;}
static unsigned inv(unsigned a) {
    unsigned v=1;
    for(int k=16;k--;) v=mul(mul(v,v),a);
    return v;
}
extern "C" int rr(int n,int m,const int* ptr,const int* ix,const int* val,int* piv,int* pc) {
    vector<int> perm(m);
    iota(perm.begin(),perm.end(),0);
    stable_sort(perm.begin(),perm.end(),[&](int i,int j){return ptr[i+1]-ptr[i]<ptr[j+1]-ptr[j];});
    vector<vector<Cell>> B(n);
    vector<unsigned> w(n);
    int r=0;
    for(int i:perm) {
        if(ptr[i]==ptr[i+1]) continue;
        int lo=n,hi=-1;
        for(int k=ptr[i];k<ptr[i+1];k++) {
            int j=ix[k]; w[j]=val[k]; lo=min(lo,j); hi=max(hi,j);
        }
        for(int j=lo;j<=hi;++j) if(w[j]) {
            if(B[j].empty()){
                piv[r]=i; pc[r++]=j;
                unsigned a=inv(w[j]);
                for(int l=j;l<=hi;++l) if(w[l]) {B[j].push_back({l,mul(w[l],a)}); w[l]=0;}
                break;
            }
            unsigned a=p-w[j];
            hi=max(hi,B[j].back().i);
            for(auto e:B[j]) {unsigned z=w[e.i]+mul(a,e.a); w[e.i]=z>=p?z-p:z;}
        }
    }
    return r;
}
''')
subprocess.run(["g++","-O3","-std=c++17","-shared","-fPIC",str(work/"rank.cpp"),"-o",str(work/"rank.so")],check=True)
(work/"fast.py").write_text(r'''
import numpy as np,ctypes
from pathlib import Path
from array import array
rr=ctypes.CDLL(str(Path(__file__).with_name("rank.so"))).rr
I=np.ctypeslib.ndpointer(np.int32,ndim=1,flags="C_CONTIGUOUS")
rr.argtypes=[ctypes.c_int,ctypes.c_int,I,I,I,I,I]
def piv(rows):
    a,b,c=array('i',[0]),array('i'),array('i')
    for v in rows:
        b.extend(v.keys()); c.extend(v.values()); a.append(len(b))
    m=len(a)-1;n=1+max(b,default=-1)
    x=np.empty(min(n,m),np.int32);y=x.copy()
    r=rr(n,m,*[np.frombuffer(u,dtype=np.int32) for u in (a,b,c)],x,y)
    return x[:r],y[:r]
def rank(rows): return len(piv(rows)[0])
''')
import fast
assert fast.rank([{0:2,1:3},{0:4,1:6}])==1
slots.rank=fast.rank
for t in (4,5):
    for H in range(3):
        for S in range(H+1):
            for sg in slots.signs(H,S):
                tic=time.monotonic()
                B=slots.Block(t,H,S,sg)
                a=B.check(0,True)
                b=B.check(1,False)
                print("block",t,H,S,sg,"D,F,T,FT,PM,PK,U,UL,K,simpleLegal,gap",a,
                      "PM,PK@1",b[-2:],"sec",round(time.monotonic()-tic,1),flush=True)
```

