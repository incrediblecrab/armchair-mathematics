```python
from pathlib import Path
from math import comb
import os, shutil, subprocess, sys, time
import numpy as np

work = Path("ps30-cvr9pxe9").resolve()
assert (work / "catalog.npz").is_file()
os.chdir(work)
t0 = time.monotonic()
p = 998244353
cat = np.load("catalog.npz")
r = [0] + [len(cat[f"c{s}"]) for s in range(1, 16)]
gf = [1] + [0]*29
rows, trees = [0], [0]
for s in range(1, 15):
    old = gf
    gf = [sum(old[d-j*s]*comb(r[s]+j-1, j) for j in range(d//s+1))
          for d in range(30)]
    rows.append(gf[29-s])
    trees.append(gf[29]-old[29])
rows.append(r[15])
trees.append(comb(r[15]+1, 2))
assert sum(trees) == 14830871802
print("s, base rows, trees", list(zip(range(1, 16), rows[1:], trees[1:])), flush=True)
need = sum(rows[s]*(16+8*s)+16 for s in range(1, 16))
print("row catalog bytes", need, flush=True)
assert need + 3*2**30 < shutil.disk_usage(".").free
for s in range(1, 16):
    cat[f"c{s}"].astype(np.uint64).tofile(f"code{s}.bin")
    cat[f"f{s}"].astype(np.uint32).tofile(f"f{s}.bin")
np.array([[0]+[pow((1-pow(q,k,p)) % p,-1,p) for k in range(1,31)]
          for q in (3,9)], dtype=np.uint32).tofile("ell.bin")

src = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using u32=uint32_t; using u64=uint64_t;
constexpr u32 P=998244353;
constexpr int TILE=256;
struct Meta { u64 off, code; };
static_assert(sizeof(Meta)==16);
struct Poly { u32 v[2][31]; };
struct Type { Poly f,h; u64 code; };
std::vector<Type> types[16];
u32 ell[2][31], K[2][31][31];
std::ofstream meta, weights;
u64 pos=0, nr=0;
int S;
std::vector<int> shape;

template<class T> void get(std::ifstream& in,T* ptr,size_t n) {
    if(!in.read(reinterpret_cast<char*>(ptr),n*sizeof(T))) throw std::runtime_error("short input");
}
template<class T> void put(std::ofstream& out,const T* ptr,size_t n) {
    if(!out.write(reinterpret_cast<const char*>(ptr),n*sizeof(T))) throw std::runtime_error("write failed");
}
void emit(const Poly& f,int b,u64 code,int j0) {
    Meta m{pos,code}; put(meta,&m,1);
    u32 w[30];
    for(int a=0;a<2;a++) for(int k=1;k<=S;k++) {
        u64 v=0;
        for(int i=1;i<=std::min(b,16);i++) v+=u64(f.v[a][i])*K[a][k][i];
        if(b>16) {
            v%=P;
            for(int i=17;i<=b;i++) v+=u64(f.v[a][i])*K[a][k][i];
        }
        w[a*S+k-1]=v%P;
    }
    put(weights,w,2*S);
    pos+=types[S].size()-j0;
    nr++;
}
void assign(int depth,int b,int prev,const Poly& f,u64 prefix) {
    if(depth==int(shape.size())) {
        emit(f,b,prefix<<1,depth && shape.back()==S ? prev : 0);
        return;
    }
    int s=shape[depth], lo=depth && shape[depth-1]==s ? prev : 0;
    for(int j=lo;j<int(types[s].size());j++) {
        const auto& t=types[s][j];
        Poly g;
        for(int a=0;a<2;a++) {
            g.v[a][0]=0;
            for(int k=1;k<=b+s;k++) {
                u64 v=0;
                for(int l=std::max(0,k-b);l<=std::min(s,k-1);l++)
                    v+=u64(t.h.v[a][l])*f.v[a][k-l];
                g.v[a][k]=v%P;
            }
        }
        assign(depth+1,b+s,j,g,(prefix<<(2*s))|t.code);
    }
}
void profiles(int rem,int lo) {
    if(!rem) {
        Poly f{}; f.v[0][1]=f.v[1][1]=1;
        assign(0,1,0,f,1);
        return;
    }
    for(int s=lo;s<=std::min(S,rem);s++) {
        shape.push_back(s); profiles(rem-s,s); shape.pop_back();
    }
}
int main(int argc,char** argv) {
    if(argc!=2) return 2;
    S=std::stoi(argv[1]);
    std::ifstream l("ell.bin",std::ios::binary); get(l,ell[0],31); get(l,ell[1],31);
    for(int a=0;a<2;a++) for(int k=1;k<=15;k++) for(int i=1;i+k<=30;i++)
        K[a][k][i]=(u64(ell[a][i])*ell[a][k]+P-ell[a][i+k])%P;
    for(int s=1;s<=S;s++) {
        std::string n=std::to_string(s);
        std::ifstream c("code"+n+".bin",std::ios::binary|std::ios::ate);
        if(!c) throw std::runtime_error("missing codes");
        size_t count=size_t(c.tellg())/8; c.seekg(0);
        std::ifstream in("f"+n+".bin",std::ios::binary);
        types[s].resize(count);
        for(auto& t:types[s]) {
            get(c,&t.code,1);
            for(int a=0;a<2;a++) {
                get(in,t.f.v[a],s+1);
                u64 z=0;
                for(int i=1;i<=s;i++) {
                    u32 x=t.f.v[a][i];
                    z+=u64(x)*ell[a][i];
                    t.h.v[a][i]=x?P-x:0;
                }
                t.h.v[a][0]=z%P;
            }
        }
    }
    meta.open("meta"+std::to_string(S)+".bin",std::ios::binary);
    weights.open("w"+std::to_string(S)+".bin",std::ios::binary);
    if(S==15) {
        for(int i=0;i<int(types[S].size());i++) emit(types[S][i].f,15,types[S][i].code,i);
    } else profiles(29-S,1);
    Meta end{pos,0}; put(meta,&end,1);
    meta.close(); weights.close();
    if(!meta || !weights) return 3;
    std::cout<<nr<<" "<<pos<<"\n";
}

// W[k] = sum_i F_A[i]*(L(i)*L(k)-L(i+k)); dot against F_B[k].
// No dot has more than 15 products, so no uint64 accumulator can overflow.
template<int D> inline void dot(const u32* w,const u32* col,int lo,int hi,u64* out) {
    constexpr int V=8;
    for(;lo+V<=hi;lo+=V,out+=V) {
        u64 a[V]={},b[V]={};
        for(int k=0;k<D;k++) {
            const u32* x=col+k*TILE+lo;
            const u32* y=x+D*TILE;
            for(int v=0;v<V;v++) {
                a[v]+=u64(w[k])*x[v]; b[v]+=u64(w[D+k])*y[v];
            }
        }
        for(int v=0;v<V;v++) out[v]=((a[v]%P)<<30)|(b[v]%P);
    }
    for(;lo<hi;lo++,out++) {
        u64 a=0,b=0;
        for(int k=0;k<D;k++) {
            a+=u64(w[k])*col[k*TILE+lo]; b+=u64(w[D+k])*col[(D+k)*TILE+lo];
        }
        *out=((a%P)<<30)|(b%P);
    }
}
template<int D> void fill(int n,int nc,const Meta* m,const u32* w,const u32* col,
                          u64 start,u64 stop,u64* out) {
    auto locate=[&](u64 x) {
        int l=0,h=n;
        while(l+1<h) { int i=(l+h)/2; if(m[i].off<=x) l=i; else h=i; }
        return l;
    };
    int begin=locate(start),end=locate(stop-1)+1;
    for(int i=begin;i<end;i+=32) {
        int ni=std::min(32,end-i), j0[32], from[32], until[32], mn=nc,mx=0;
        for(int l=0;l<ni;l++) {
            u64 a=m[i+l].off,b=m[i+l+1].off;
            j0[l]=nc-int(b-a);
            from[l]=j0[l]+int(std::max(a,start)-a);
            until[l]=j0[l]+int(std::min(b,stop)-a);
            mn=std::min(mn,from[l]); mx=std::max(mx,until[l]);
        }
        for(int t=mn/TILE;t*TILE<mx;t++) for(int l=0;l<ni;l++) {
            int lo=std::max(t*TILE,from[l]),hi=std::min((t+1)*TILE,until[l]);
            if(lo<hi) dot<D>(w+size_t(i+l)*2*D,col+size_t(t)*2*D*TILE,
                lo-t*TILE,hi-t*TILE,out+(m[i+l].off+u64(lo-j0[l])-start));
        }
    }
}
extern "C" void keys(int s,int n,int nc,const Meta* m,const u32* w,const u32* col,
                     u64 start,u64 stop,u64* out) {
    if(start>=stop) return;
    #define CASE(d) case d: fill<d>(n,nc,m,w,col,start,stop,out);break;
    switch(s) {
        CASE(1) CASE(2) CASE(3) CASE(4) CASE(5) CASE(6) CASE(7) CASE(8)
        CASE(9) CASE(10) CASE(11) CASE(12) CASE(13) CASE(14) CASE(15)
        default: std::abort();
    }
}
'''
Path("engine.cpp").write_text(src)
cxx = shutil.which("c++")
assert cxx
flags = [cxx, "-std=c++17", "-O3", "-march=native", "engine.cpp"]
subprocess.run(flags+["-o","builder"], check=True)
subprocess.run(flags+["-shared","-fPIC","-o","engine.so"], check=True)
for s in range(15, 0, -1):
    out = subprocess.check_output(["./builder",str(s)], text=True)
    assert tuple(map(int,out.split())) == (rows[s],trees[s])
    assert Path(f"w{s}.bin").stat().st_size == rows[s]*8*s
print("all base rows materialized, counts independently verified; seconds",
      round(time.monotonic()-t0,2), flush=True)

Path("engine.py").write_text(r'''
import ctypes as C
from pathlib import Path
import numpy as np
from functools import lru_cache
root=Path(__file__).resolve().parent
lib=C.CDLL(str(root/"engine.so"))
ptr=C.c_void_p
lib.keys.argtypes=[C.c_int,C.c_int,C.c_int,ptr,ptr,ptr,C.c_uint64,C.c_uint64,ptr]
lib.keys.restype=None
def meta(s):
    return np.memmap(root/f"meta{s}.bin",mode="r",dtype=np.uint64).reshape(-1,2)
@lru_cache(maxsize=2)
def tables(s):
    m=meta(s)
    w=np.memmap(root/f"w{s}.bin",mode="r",dtype=np.uint32).reshape(-1,2,s)
    f=np.fromfile(root/f"f{s}.bin",dtype=np.uint32).reshape(-1,2,s+1)
    nc=len(f)
    col=np.zeros(((nc+255)//256,2,s,256),dtype=np.uint32)
    for t,block in enumerate(col):
        z=f[t*256:(t+1)*256,:,1:]
        block[:,:,:len(z)]=z.transpose(1,2,0)
    return nc,m,w,col
def keys(s,start,stop):
    nc,m,w,col=tables(s)
    assert 0<=start<=stop<=int(m[-1,0])
    out=np.empty(stop-start,dtype=np.uint64)
    lib.keys(s,len(m)-1,nc,m.ctypes.data,w.ctypes.data,col.ctypes.data,
             start,stop,out.ctypes.data)
    return out
def decode(s,rank):
    nc,m,_,_=tables(s)
    i=int(np.searchsorted(m[:,0],np.uint64(rank),side="right"))-1
    j=nc+rank-int(m[i+1,0])
    codes=np.memmap(root/f"code{s}.bin",mode="r",dtype=np.uint64)
    return (int(m[i,1]),int(codes[j]))
''')
sys.path.insert(0,str(work))
import engine

# Independent scalar verification, including both ends of each rank interval.
def F_from_code(c,a):
    stack=[]
    for bit in bin(c)[2:]:
        if bit=="1":
            stack.append([0,1])
        else:
            f=stack.pop()
            if not stack:
                return f
            h=[sum(x*ell[a][k] for k,x in enumerate(f))%p]+[(-x)%p for x in f[1:]]
            g=stack.pop()
            prod=[0]*(len(g)+len(h)-1)
            for i,x in enumerate(g):
                for j,y in enumerate(h):
                    prod[i+j]+=x*y
            stack.append([v%p for v in prod])
ell=[[0]+[pow((1-pow(q,k,p))%p,-1,p) for k in range(1,31)] for q in (3,9)]
def direct(s,rank):
    A,B=engine.decode(s,rank)
    result=[]
    for a in range(2):
        f,g=F_from_code(A,a),F_from_code(B,a)
        lf=sum(x*ell[a][i] for i,x in enumerate(f))
        lg=sum(x*ell[a][j] for j,x in enumerate(g))
        cross=sum(x*y*ell[a][i+j] for i,x in enumerate(f) for j,y in enumerate(g))
        result.append((lf*lg-cross)%p)
    return (result[0]<<30)|result[1]
for s in range(1,16):
    for start in {0,trees[s]//3,max(0,trees[s]-263)}:
        stop=min(start+263,trees[s])
        v=engine.keys(s,start,stop)
        for i in {0,min(7,len(v)-1),len(v)-1}:
            assert int(v[i])==direct(s,start+i), (s,start+i)

# Persist two canonical rank intervals, ready to pool with later batches.
size=1<<23
for s in (14,15):
    t=time.monotonic()
    v=engine.keys(s,0,size)
    v.tofile(f"seed{s}.u64")
    print("seed",s,"ranks",[0,size],"seconds",round(time.monotonic()-t,3),
          "q3,q9 first",divmod(int(v[0]),1<<30),flush=True)
del v
v=np.concatenate([np.memmap(f"seed{s}.u64",mode="r",dtype=np.uint64) for s in (14,15)])
v.sort()
def equal_pairs(v):
    count=0
    for d in range(1,len(v)):
        matches=int(np.count_nonzero(v[d:]==v[:-d]))
        if not matches: break
        count+=matches
    return count
tied=np.unique(v[1:][v[1:]==v[:-1]])
print("pooled seed classes",len(v),"q3 tied pairs",equal_pairs(v>>np.uint64(30)),
      "joint tied pairs",equal_pairs(v))
for x in tied:
    hits=[]
    for s in (14,15):
        u=np.memmap(f"seed{s}.u64",mode="r",dtype=np.uint64)
        hits.extend((s,int(i),engine.decode(s,int(i))) for i in np.flatnonzero(u==x))
    print("joint",divmod(int(x),1<<30),hits)
print("disk_free_GiB",shutil.disk_usage(".").free//2**30,
      "total_seconds",round(time.monotonic()-t0,2))
```
