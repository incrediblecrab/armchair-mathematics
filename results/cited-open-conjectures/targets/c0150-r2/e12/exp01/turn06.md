```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, prod
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
import numpy as np

P = 998244353
N = 14830871802
shards = (6, 7)
L = [[0] + [pow((1-pow(q,k,P)) % P, -1, P) for k in range(1,31)] for q in (3,9)]
den = tuple(prod(1-pow(q,k,P) for k in range(1,31)) % P for q in (3,9))
assert den == (861180377, 194505827)

gf = [1]+[0]*29
counts, rows = [], []
for s in range(1,15):
    old = gf
    r = old[s-1]
    gf = [sum(old[d-s*j]*comb(r+j-1,j) for j in range(d//s+1)) for d in range(30)]
    counts.append(gf[29]-old[29])
    rows.append(gf[29-s])
counts.append(comb(gf[14]+1,2))
rows.append(gf[14])
assert sum(counts) == N

# For a single shard, the bin and shard fix 12 of the 30 bits of S(3).
# An 8-byte record retains the other 18 bits, all 30 bits of S(9), and
# the high 16 bits of the tree rank. Replay only the indicated 2^18 ranks
# for a joint tie. Process shards sequentially to bound peak scratch space.
src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif
using u=uint32_t; using U=uint64_t; using i=int32_t; using I=int64_t;
constexpr u P=998244353; constexpr int T=128;
struct Poly{u v[2][31]{};};
struct Tree{Poly f,h;U code;int mx,last;};
std::vector<Tree> cat[16];
u L[2][31],K[2][16][31];
FILE* openout(const std::string& n){
    FILE* f=fopen(n.c_str(),"wb");if(!f)throw std::runtime_error("open "+n);return f;
}
template<class A> void put(FILE* f,const A* x,size_t n){
    if(fwrite(x,sizeof(A),n,f)!=n)throw std::runtime_error("short write");
}
void closeout(FILE* f){if(fclose(f))throw std::runtime_error("close failed");}
u pw(u x,u e){U z=1;while(e){if(e&1)z=z*x%P;x=U(x)*x%P;e>>=1;}return z;}
Poly attach(const Poly& f,int b,const Poly& h,int s){
    Poly g;
    for(int a=0;a<2;a++)for(int k=1;k<=s+b;k++){
        U z=0;
        for(int j=std::max(0,k-b);j<=std::min(s,k-1);j++)z+=U(f.v[a][k-j])*h.v[a][j];
        g.v[a][k]=z%P;
    }
    return g;
}
void init(){
    for(int a=0;a<2;a++){
        for(int k=1;k<=30;k++)L[a][k]=pw((P+1-pw(a?9:3,k))%P,P-2);
        for(int k=1;k<=15;k++)for(int j=1;k+j<=30;j++)
            K[a][k][j]=(U(L[a][k])*L[a][j]+P-L[a][k+j])%P;
    }
    for(int n=1;n<=15;n++){
        auto save=[&](const Poly& f,U code,int mx,int last){
            Tree t{f,{},code,mx,last};
            for(int a=0;a<2;a++){
                U z=0;for(int k=1;k<=n;k++){u x=f.v[a][k];z+=U(x)*L[a][k];t.h.v[a][k]=x?P-x:0;}
                t.h.v[a][0]=z%P;
            }
            cat[n].push_back(t);
        };
        if(n==1){Poly f;f.v[0][1]=f.v[1][1]=1;save(f,2,0,0);}
        for(int s=1;s<n;s++)for(auto& b:cat[n-s])if(b.mx<=s)
            for(int j=b.mx==s?b.last:0;j<int(cat[s].size());j++){
                auto& t=cat[s][j];
                save(attach(b.f,n-s,t.h,s),(((b.code>>1)<<(2*s))|t.code)<<1,s,j);
            }
        FILE* codes=openout("c"+std::to_string(n)),*coeff=openout("f"+std::to_string(n));
        for(auto& t:cat[n]){
            put(codes,&t.code,1);
            for(int a=0;a<2;a++)put(coeff,t.f.v[a]+1,n);
        }
        closeout(codes);closeout(coeff);
    }
    assert(cat[15].size()==87811);
}
i center(u x){return x>P/2?i(x)-i(P):i(x);}
inline u red(I x){
    i t=i(u(x)*u(2-P));
    I y=(x-I(t)*P)/(I(1)<<32)+2*I(P);
    if(y>=2*I(P))y-=2*I(P);if(y>=P)y-=P;
    return u(y);
}
struct Row{U off;int j;i w[2][15];};
struct Hit{U record;u bin;};
std::vector<Row> batch;
std::vector<i> c3,c9;
std::vector<Hit> local[2];
std::vector<U> buf[256];
FILE *mf,*wf,*files[256]{};
int S,nc,shape[30],shard;
U total=0,kept=0;
void flush(int b){
    auto& v=buf[b];if(v.empty())return;
    if(!files[b])files[b]=openout("bin"+std::to_string(b));
    put(files[b],v.data(),v.size());v.clear();
}
template<int D> void calc(){
    int nt=(nc+T-1)/T;
    local[0].clear();local[1].clear();
    #pragma omp parallel for num_threads(2) schedule(static) if(nt>=8)
    for(int tile=0;tile<nt;tile++){
        int tid=0;
        #ifdef _OPENMP
        tid=omp_get_thread_num();
        #endif
        int base=tile*T,hi=std::min(T,nc-base);
        const auto* c=c3.data()+size_t(base)*D;
        for(const auto& row:batch){
            int lo=std::max(0,row.j-base);if(lo>=hi)continue;
            alignas(64) I z[T]{};
            for(int k=0;k<D;k++){
                I w=row.w[0][k];
                #pragma omp simd
                for(int l=0;l<T;l++)z[l]+=w*c[k*T+l];
            }
            alignas(64) u xx[T];
            #pragma omp simd
            for(int l=0;l<T;l++)xx[l]=red(z[l]);
            for(int l=lo;l<hi;l++)if((xx[l]&15)==u(shard)){
                int j=base+l;const auto* v=c9.data()+size_t(j)*D;
                I z9=0;for(int k=0;k<D;k++)z9+=I(row.w[1][k])*v[k];
                U rank=row.off+j-row.j;
                U mid=(xx[l]>>4)&((1u<<18)-1);
                local[tid].push_back({(mid<<46)|(U(red(z9))<<16)|(rank>>18),xx[l]>>22});
            }
        }
    }
    for(auto& v:local){
        kept+=v.size();if(kept>1000000000ULL)throw std::runtime_error("shard storage cap");
        for(auto h:v){auto& a=buf[h.bin];a.push_back(h.record);if(a.size()==4096)flush(h.bin);}
    }
}
void run(){
    if(batch.empty())return;
    #define CASE(d) case d:calc<d>();break;
    switch(S){CASE(1) CASE(2) CASE(3) CASE(4) CASE(5) CASE(6) CASE(7) CASE(8)
              CASE(9) CASE(10) CASE(11) CASE(12) CASE(13) CASE(14) CASE(15)}
    batch.clear();
}
void emit(const Poly& f,int b,U code,int j){
    U meta[2]={total,code};put(mf,meta,2);
    Row r{};r.off=total;r.j=j;
    u raw[30];
    for(int a=0;a<2;a++)for(int k=1;k<=S;k++){
        U x=0;for(int h=1;h<=std::min(16,b);h++)x+=U(f.v[a][h])*K[a][k][h];
        if(b>16){x%=P;for(int h=17;h<=b;h++)x+=U(f.v[a][h])*K[a][k][h];}
        u val=x%P;raw[a*S+k-1]=val;
        r.w[a][k-1]=center((U(val)<<32)%P);
    }
    if(batch.empty())for(int a=0;a<2;a++){
        U z=0;I m=0;
        for(int k=0;k<S;k++){
            u v=cat[S][j].f.v[a][k+1];
            z+=U(v)*raw[a*S+k];m+=I(center(v))*r.w[a][k];
        }
        assert(z%P==red(m));
    }
    put(wf,raw,2*S);batch.push_back(r);total+=nc-j;if(batch.size()==64)run();
}
void assign(int d,int len,const Poly& f,int b,U code,int prev){
    if(d==len){emit(f,b,code<<1,d&&shape[d-1]==S?prev:0);return;}
    int s=shape[d];
    for(int j=d&&shape[d-1]==s?prev:0;j<int(cat[s].size());j++){
        auto& t=cat[s][j];
        assign(d+1,len,attach(f,b,t.h,s),b+s,(code<<(2*s))|t.code,j);
    }
}
void profiles(int rem,int lo,int d){
    if(!rem){Poly f;f.v[0][1]=f.v[1][1]=1;assign(0,d,f,1,1,0);return;}
    for(int s=lo;s<=std::min(S,rem);s++){
        if(rem!=s && rem<2*s)continue;
        shape[d]=s;profiles(rem-s,s,d+1);
    }
}
int main(int argc,char** argv){
    assert(argc==17);shard=atoi(argv[1]);assert(shard>=0&&shard<16);
    init();batch.reserve(64);
    for(S=15;S;S--){
        if(std::filesystem::space(".").available<(U(8)<<30))throw std::runtime_error("free-space floor");
        mf=openout("m"+std::to_string(S));wf=openout("w"+std::to_string(S));
        U before=total;nc=cat[S].size();
        c3.assign(size_t((nc+T-1)/T)*T*S,0);c9.resize(size_t(nc)*S);
        for(int j=0;j<nc;j++)for(int k=0;k<S;k++){
            c3[(size_t(j/T)*S+k)*T+j%T]=center(cat[S][j].f.v[0][k+1]);
            c9[size_t(j)*S+k]=center(cat[S][j].f.v[1][k+1]);
        }
        if(S==15){for(int j=0;j<nc;j++)emit(cat[S][j].f,15,cat[S][j].code,j);}
        else profiles(29-S,1,0);
        run();assert(total-before==strtoull(argv[S+1],nullptr,10));
        U end[2]={total,0};put(mf,end,2);closeout(mf);closeout(wf);
    }
    assert(total==14830871802ULL);
    for(int b=0;b<256;b++){flush(b);if(files[b])closeout(files[b]);}
    printf("%llu %llu\n",(unsigned long long)total,(unsigned long long)kept);
}
'''

def tree(code):
    stack = []
    for pos,bit in enumerate(bin(code)[2:],1):
        if bit == "1":
            stack.append([])
        else:
            t = tuple(stack.pop())
            if not stack:
                assert pos == code.bit_length()
                return t
            stack[-1].append(t)
    raise ValueError("unbalanced code")

def canonical(t):
    adj = []
    def visit(t,p):
        v = len(adj)
        adj.append([])
        if p >= 0:
            adj[p].append(v)
            adj[v].append(p)
        for u in t:
            visit(u,v)
    visit(t,-1)
    assert len(adj) == 30
    def rooted(v,p):
        return tuple(sorted(rooted(u,v) for u in adj[v] if u!=p))
    return min(rooted(v,-1) for v in range(30))

def field(t,a):
    @cache
    def poly(t):
        f = [0,1]
        for u in t:
            g = poly(u)
            h = [sum(x*L[a][k] for k,x in enumerate(g)) % P]+[-x for x in g[1:]]
            v = [0]*(len(f)+len(h)-1)
            for j,x in enumerate(f):
                for k,y in enumerate(h):
                    v[j+k] += x*y
            f = [x % P for x in v]
        return f
    return sum(x*L[a][k] for k,x in enumerate(poly(t))) % P

def coefficients(t,w):
    bits = comb(30+w,30).bit_length()+1
    mask = (1 << (bits*(w+1)))-1
    @cache
    def dp(t):
        children = [dp(u) for u in t]
        vals = []
        for c in range(w+1):
            v = 1 << (bits*c)
            for total,cond in children:
                v = (v*(total-cond[c])) & mask
            vals.append(v)
        return sum(vals),vals
    z = dp(t)[0]
    return [(z >> (bits*k)) & ((1<<bits)-1) for k in range(w+1)]

def process(exe, wd, sh):
    assert shutil.disk_usage(wd).free >= 32*2**30
    raw = subprocess.check_output([str(exe),str(sh),*map(str,counts)],cwd=wd,text=True)
    total,kept = map(int,raw.split())
    assert total == N
    print("generated",total,"shard",sh,"retained",kept,flush=True)
    grouped = first_pairs = joint_pairs = 0
    ties = {}
    for path in sorted(wd.glob("bin*")):
        b = int(path.name[3:])
        v = np.fromfile(path,dtype=np.uint64)
        path.unlink()
        grouped += len(v)
        v.sort()
        mid = v >> np.uint64(46)
        bounds = np.r_[0,np.flatnonzero(mid[1:]!=mid[:-1])+1,len(v)]
        n = np.diff(bounds)
        first_pairs += int(n @ (n-1))//2
        keys = v >> np.uint64(16)
        for key in np.unique(keys[1:][keys[1:]==keys[:-1]]):
            lo = int(np.searchsorted(keys,key,side="left"))
            hi = int(np.searchsorted(keys,key,side="right"))
            x = (b<<22) | ((int(key)>>30)<<4) | sh
            y = int(key) & ((1<<30)-1)
            assert x<P and y<P and (x,y) not in ties
            ties[x,y] = Counter(int(z)&65535 for z in v[lo:hi])
            joint_pairs += comb(hi-lo,2)
        del v,mid,bounds,n,keys
    assert grouped == kept

    metas = {s:np.memmap(wd/f"m{s}",mode="r",dtype=np.uint64).reshape(-1,2)
             for s in range(1,16)}
    for s,m in metas.items():
        assert len(m)-1 == rows[s-1]
        assert int(m[-1,0])-int(m[0,0]) == counts[s-1]
    @cache
    def tables(s):
        w = np.memmap(wd/f"w{s}",mode="r",dtype=np.uint32).reshape(-1,2,s)
        f = np.fromfile(wd/f"f{s}",dtype=np.uint32).reshape(-1,2,s).astype(np.uint64)
        c = np.fromfile(wd/f"c{s}",dtype=np.uint64)
        assert len(c)==len(f) and len(w)==len(metas[s])-1
        return f,w,c

    def recover(x,y,tag):
        found = []
        start,stop = tag<<18,min((tag+1)<<18,N)
        for s,m in metas.items():
            lo,hi = max(start,int(m[0,0])),min(stop,int(m[-1,0]))
            if lo>=hi:
                continue
            f,w,c = tables(s)
            i = int(np.searchsorted(m[:,0],np.uint64(lo),side="right"))-1
            while lo<hi:
                a,e = int(m[i,0]),int(m[i+1,0])
                end = min(hi,e)
                j0,j1 = len(f)+lo-e,len(f)+end-e
                assert 0<=j0<j1<=len(f)
                # Each dot has <=15 unsigned products strictly below P^2.
                xs = (f[j0:j1,0] @ w[i,0].astype(np.uint64)) % np.uint64(P)
                for j in j0+np.flatnonzero(xs==x):
                    yy = int(f[j,1] @ w[i,1].astype(np.uint64)) % P
                    if yy==y:
                        found.append((int(m[i,1]),int(c[j])))
                i += 1
                lo = end
        return found

    tested = 0
    for (x,y),tags in sorted(ties.items()):
        hits = []
        for tag,n in tags.items():
            h = recover(x,y,tag)
            assert len(h)==n,(x,y,tag,n,h)
            hits.extend(h)
        ts = [tree(a)+(tree(b),) for a,b in hits]
        assert len(set(map(canonical,ts)))==len(ts)
        for t in ts:
            assert tuple(field(t,k) for k in (0,1)) == (x,y)
        for i,j in combinations(range(len(hits)),2):
            print("TIE",x,y,*hits[i],*hits[j],flush=True)
            for w in (16,32,64,128,256,435):
                v,h = coefficients(ts[i],w),coefficients(ts[j],w)
                k = next((k for k in range(w+1) if v[k]!=h[k]),None)
                if k is not None:
                    print("DIFFERENCE",x,y,k,v[k],h[k],flush=True)
                    break
            else:
                for d in range(1,31):
                    for k in range(435,d-1,-1):
                        v[k] -= v[k-d]
                print("EQUAL",*hits[i],*hits[j],"numerator ascending",v,flush=True)
            tested += 1
    assert tested == joint_pairs
    tables.cache_clear()
    print("SHARD",sh,"grouped",grouped,"q3_pairs",first_pairs,"joint_pairs",joint_pairs,
          "complete",True,flush=True)

t0 = time.monotonic()
with tempfile.TemporaryDirectory(prefix="ps30-",dir=".") as name:
    root = Path(name).resolve()
    (root/"s.cpp").write_text(src)
    cmd = [shutil.which("c++") or "c++","-std=c++17","-O3","-march=native","s.cpp","-o","s"]
    if subprocess.run(cmd+["-fopenmp"],cwd=root,stderr=subprocess.PIPE).returncode:
        subprocess.run(cmd,cwd=root,check=True)
    for sh in shards:
        if sh!=shards[0] and time.monotonic()-t0>135:
            print("not started: shard",sh,flush=True)
            break
        with tempfile.TemporaryDirectory(prefix=f"sh{sh}-",dir=root) as work:
            process(root/"s",Path(work),sh)
        print("elapsed_seconds",round(time.monotonic()-t0,2),flush=True)
```
