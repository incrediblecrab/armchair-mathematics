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

P, N = 998244353, 14830871802
L = [[0]+[pow((1-pow(q,k,P)) % P,-1,P) for k in range(1,31)] for q in (3,9)]
den = tuple(prod(1-pow(q,k,P) for k in range(1,31)) % P for q in (3,9))
assert den == (861180377,194505827)

gf = [1]+[0]*29
rows, counts, rooted = {}, {}, {}
for s in range(1,15):
    old = gf
    rooted[s] = r = old[s-1]
    gf = [sum(old[d-s*j]*comb(r+j-1,j) for j in range(d//s+1)) for d in range(30)]
    rows[s], counts[s] = gf[29-s], gf[29]-old[29]
rooted[15] = rows[15] = gf[14]
counts[15] = comb(gf[14]+1,2)
assert sum(counts.values()) == N

# Completed disjoint shards from outputs 3-7, excluding the overlapping pilots.
stats = dict(enumerate([
    (926960405,6886236194,5), (926975830,6886332785,7),
    (926888942,6885043969,9), (926940650,6885771048,11),
    (926902631,6885448885,7), (926957692,6886007905,9),
    (926915548,6885310014,8), (926928688,6885746190,6),
    (926888553,6884994893,3), (926863286,6884698147,5),
    (926969504,6886286088,8)
]))
hist = Counter([
    12,12,13,12,12,
    11,11,13,13,11,13,12,13,12,11,11,13,12,12,12,12,12,13,14,12,14,14,12,12,13,12,9,
    12,12,12,13,11,10,12,11,13,12,13,12,13,13,13,11,
    9,13,11,12,12,13,13,11, 12,13,13,12,12,10,
    11,12,14, 15,12,13,11,13, 12,11,13,13,14,12,13,11
])
assert hist.total() == sum(v[2] for v in stats.values()) == 78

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
using u=uint32_t;using U=uint64_t;using i=int32_t;using I=int64_t;
constexpr u P=998244353;constexpr int T=128;
std::string path(char c,int s){return std::string(1,c)+std::to_string(s);}
FILE* output(std::string n){FILE* f=fopen(n.c_str(),"wb");if(!f)throw std::runtime_error(n);return f;}
template<class A> void put(FILE* f,const A* a,size_t n){if(fwrite(a,sizeof(A),n,f)!=n)throw std::runtime_error("short write");}
void finish(FILE* f){if(fclose(f))throw std::runtime_error("close");}
template<class A> std::vector<A> readall(std::string n){
    auto bytes=std::filesystem::file_size(n);assert(bytes%sizeof(A)==0);
    std::vector<A> v(bytes/sizeof(A));FILE* f=fopen(n.c_str(),"rb");
    if(!f||fread(v.data(),sizeof(A),v.size(),f)!=v.size())throw std::runtime_error(n);
    fclose(f);return v;
}
struct Meta{U off,code;};
static_assert(sizeof(Meta)==16);
struct Poly{u v[2][31]{};};
struct Tree{Poly f,h;U code;int mx,last;};
std::vector<Tree> cat[16];u L[2][31],K[2][16][31];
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
void catalog(){
    for(int a=0;a<2;a++){
        for(int k=1;k<=30;k++)L[a][k]=pw((P+1-pw(a?9:3,k))%P,P-2);
        for(int k=1;k<=15;k++)for(int j=1;k+j<=30;j++)
            K[a][k][j]=(U(L[a][k])*L[a][j]+P-L[a][k+j])%P;
    }
    for(int n=1;n<=15;n++){
        auto save=[&](const Poly& f,U code,int mx,int last){
            Tree t{f,{},code,mx,last};
            for(int a=0;a<2;a++){
                U z=0;
                for(int k=1;k<=n;k++){u x=f.v[a][k];z+=U(x)*L[a][k];t.h.v[a][k]=x?P-x:0;}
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
        FILE* c=output(path('c',n)),*g=output(path('f',n));
        for(auto& t:cat[n]){
            put(c,&t.code,1);for(int a=0;a<2;a++)put(g,t.f.v[a]+1,n);
        }
        finish(c);finish(g);
    }
}
U total=0;int S,shape[30];FILE *mf,*wf;
void emit(const Poly& f,int b,U code,int j){
    Meta m{total,code};put(mf,&m,1);
    u w[30];
    for(int a=0;a<2;a++)for(int k=1;k<=S;k++){
        U x=0;for(int h=1;h<=std::min(16,b);h++)x+=U(f.v[a][h])*K[a][k][h];
        if(b>16){x%=P;for(int h=17;h<=b;h++)x+=U(f.v[a][h])*K[a][k][h];}
        w[a*S+k-1]=x%P;
    }
    put(wf,w,2*S);total+=cat[S].size()-j;
}
void assign(int d,int len,const Poly& f,int b,U code,int prev){
    if(d==len){emit(f,b,code<<1,d&&shape[d-1]==S?prev:0);return;}
    int s=shape[d];
    for(int j=d&&shape[d-1]==s?prev:0;j<int(cat[s].size());j++){
        auto& t=cat[s][j];assign(d+1,len,attach(f,b,t.h,s),b+s,(code<<(2*s))|t.code,j);
    }
}
void profiles(int rem,int lo,int d){
    if(!rem){Poly f;f.v[0][1]=f.v[1][1]=1;assign(0,d,f,1,1,0);return;}
    for(int s=lo;s<=std::min(S,rem);s++){
        if(rem!=s && rem<2*s)continue;
        shape[d]=s;profiles(rem-s,s,d+1);
    }
}
void prep(){
    catalog();
    for(S=15;S>0;S--){
        mf=output(path('m',S));wf=output(path('w',S));
        if(S==15){for(int j=0;j<int(cat[S].size());j++)emit(cat[S][j].f,S,cat[S][j].code,j);}
        else profiles(29-S,1,0);
        Meta end{total,0};put(mf,&end,1);finish(mf);finish(wf);
    }
    assert(total==14830871802ULL);
}
i center(u x){return x>P/2?i(x)-i(P):i(x);}
inline u red(I x){
    i t=i(u(x)*u(2-P));
    I y=(x-I(t)*P)/(I(1)<<32)+2*I(P);
    if(y>=2*I(P))y-=2*I(P);if(y>=P)y-=P;
    return u(y);
}
struct Hit{U word;u bin;};
std::vector<Hit> local[2];std::vector<U> buf[256];FILE* files[256]{};
U kept=0;int shard;
void flush(int b){
    auto& v=buf[b];if(v.empty())return;
    if(!files[b])files[b]=output(path('b',b));
    put(files[b],v.data(),v.size());v.clear();
}
template<int D> void scan(){
    auto m=readall<Meta>(path('m',D));auto w=readall<u>(path('w',D));
    auto f=readall<u>(path('f',D));int nc=f.size()/(2*D),nt=(nc+T-1)/T;
    assert(w.size()==(m.size()-1)*2*D);
    for(auto& x:w)x=(U(x)<<32)%P;
    std::vector<i> c3(size_t(nt)*D*T),c9(size_t(nc)*D);
    for(int j=0;j<nc;j++)for(int k=0;k<D;k++){
        c3[(size_t(j/T)*D+k)*T+j%T]=center(f[(2*j)*D+k]);
        c9[size_t(j)*D+k]=center(f[(2*j+1)*D+k]);
    }
    assert(m.front().off==total);
    for(int b=0;b<int(m.size())-1;b+=64){
        int nr=std::min(64,int(m.size())-1-b);
        i weight[64][2][D];int j0[64];
        for(int r=0;r<nr;r++){
            j0[r]=nc-int(m[b+r+1].off-m[b+r].off);assert(j0[r]>=0&&j0[r]<nc);
            for(int a=0;a<2;a++)for(int k=0;k<D;k++)
                weight[r][a][k]=center(w[(size_t(b+r)*2+a)*D+k]);
        }
        local[0].clear();local[1].clear();
        #pragma omp parallel for num_threads(2) schedule(static) if(nt>=8)
        for(int tile=0;tile<nt;tile++){
            int tid=0;
            #ifdef _OPENMP
            tid=omp_get_thread_num();
            #endif
            int base=tile*T,hi=std::min(T,nc-base);
            const i* col=c3.data()+size_t(base)*D;
            for(int r=0;r<nr;r++){
                int lo=std::max(0,j0[r]-base);if(lo>=hi)continue;
                alignas(64) I z[T]{};
                for(int k=0;k<D;k++){
                    I v=weight[r][0][k];
                    #pragma omp simd
                    for(int l=0;l<T;l++)z[l]+=v*col[k*T+l];
                }
                alignas(64) u xx[T];
                #pragma omp simd
                for(int l=0;l<T;l++)xx[l]=red(z[l]);
                for(int l=lo;l<hi;l++)if((xx[l]&15)==u(shard)){
                    int j=base+l;I y=0;
                    for(int k=0;k<D;k++)y+=I(weight[r][1][k])*c9[size_t(j)*D+k];
                    U rank=m[b+r].off+j-j0[r],mid=(xx[l]>>4)&262143;
                    local[tid].push_back({(mid<<46)|(U(red(y))<<16)|(rank>>18),xx[l]>>22});
                }
            }
        }
        for(auto& a:local){
            kept+=a.size();if(kept>1000000000ULL)throw std::runtime_error("storage cap");
            for(auto h:a){auto& v=buf[h.bin];v.push_back(h.word);if(v.size()==4096)flush(h.bin);}
        }
    }
    total=m.back().off;
}
int main(int argc,char** argv){
    assert(argc==2);shard=atoi(argv[1]);
    if(shard<0){prep();return 0;}assert(shard<16);
    #define CASE(d) case d:scan<d>();break;
    for(int s=15;s>0;s--){
        if(std::filesystem::space(".").available<(U(8)<<30))throw std::runtime_error("free-space floor");
        switch(s){CASE(1) CASE(2) CASE(3) CASE(4) CASE(5) CASE(6) CASE(7) CASE(8)
                  CASE(9) CASE(10) CASE(11) CASE(12) CASE(13) CASE(14) CASE(15)}
    }
    for(int b=0;b<256;b++){flush(b);if(files[b])finish(files[b]);}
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

def joined(pair):
    a,b = pair
    return tree(a)+(tree(b),)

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

start = time.monotonic()
equals = []
with tempfile.TemporaryDirectory(prefix="ps30-",dir=".") as name:
    wd = Path(name).resolve()
    assert shutil.disk_usage(wd).free >= 32*2**30
    (wd/"s.cpp").write_text(src)
    cmd = [shutil.which("c++") or "c++","-std=c++17","-O3","-march=native","s.cpp","-o","s"]
    if subprocess.run(cmd+["-fopenmp"],cwd=wd,stderr=subprocess.PIPE).returncode:
        subprocess.run(cmd,cwd=wd,check=True)
    subprocess.run(["./s","-1"],cwd=wd,check=True)

    metas, weights, cols, codes = {}, {}, {}, {}
    off = 0
    for s in range(15,0,-1):
        m = metas[s] = np.memmap(wd/f"m{s}",mode="r",dtype=np.uint64).reshape(-1,2)
        assert len(m)-1 == rows[s] and int(m[0,0]) == off
        off += counts[s]
        assert int(m[-1,0]) == off
        weights[s] = np.memmap(wd/f"w{s}",mode="r",dtype=np.uint32).reshape(rows[s],2,s)
        cols[s] = np.fromfile(wd/f"f{s}",dtype=np.uint32).reshape(rooted[s],2,s).astype(np.uint64)
        codes[s] = np.fromfile(wd/f"c{s}",dtype=np.uint64)
        assert len(np.unique(codes[s])) == len(codes[s]) == rooted[s]
    assert off == N

    def recover(x,y,tag):
        hits = []
        start,stop = tag<<18,min((tag+1)<<18,N)
        for s,m in metas.items():
            pos,lim = max(start,int(m[0,0])),min(stop,int(m[-1,0]))
            if pos>=lim:
                continue
            f,w,c = cols[s],weights[s],codes[s]
            row = int(np.searchsorted(m[:,0],np.uint64(pos),side="right"))-1
            while pos<lim:
                end = int(m[row+1,0])
                hi = min(end,lim)
                j0,j1 = len(f)+pos-end,len(f)+hi-end
                assert 0<=j0<j1<=len(f)
                xs = (f[j0:j1,0] @ w[row,0].astype(np.uint64)) % np.uint64(P)
                for j in j0+np.flatnonzero(xs==x):
                    if int(f[j,1] @ w[row,1].astype(np.uint64)) % P == y:
                        hits.append((int(m[row,1]),int(c[j])))
                row += 1
                pos = hi
        return hits

    durations = []
    for sh in range(11,16):
        if durations and time.monotonic()-start+1.15*max(durations)+6 > 287:
            print("not started: shard",sh,flush=True)
            break
        t0 = time.monotonic()
        assert not list(wd.glob("b[0-9]*"))
        total,kept = map(int,subprocess.check_output(["./s",str(sh)],cwd=wd,text=True).split())
        assert total == N
        grouped = first_pairs = joint_pairs = tested = 0
        ties = {}
        for path in sorted(wd.glob("b[0-9]*")):
            b = int(path.name[1:])
            v = np.fromfile(path,dtype=np.uint64)
            path.unlink()
            grouped += len(v)
            v.sort()
            freq = np.bincount((v>>np.uint64(46)).astype(np.int32))
            first_pairs += int(freq @ (freq-1))//2
            key = v>>np.uint64(16)
            for val in np.unique(key[1:][key[1:]==key[:-1]]):
                lo,hi = (int(np.searchsorted(key,val,side=h)) for h in ("left","right"))
                x = (b<<22) | ((int(val)>>30)<<4) | sh
                y = int(val)&((1<<30)-1)
                assert x<P and y<P and (x,y) not in ties
                ties[x,y] = Counter(int(z)&65535 for z in v[lo:hi])
                joint_pairs += comb(hi-lo,2)
            del v,key,freq
        assert grouped == kept
        shard_hist = Counter()
        for (x,y),tags in sorted(ties.items()):
            hit = []
            for tag,n in tags.items():
                h = recover(x,y,tag)
                assert len(h)==n,(x,y,tag,n,h)
                hit.extend(h)
            ts = list(map(joined,hit))
            assert len(set(map(canonical,ts)))==len(ts)
            assert all(tuple(field(t,a) for a in range(2))==(x,y) for t in ts)
            for i,j in combinations(range(len(hit)),2):
                for w in (16,32,64,128,256,435):
                    f,g = coefficients(ts[i],w),coefficients(ts[j],w)
                    k = next((k for k in range(w+1) if f[k]!=g[k]),None)
                    if k is not None:
                        shard_hist[k] += 1
                        print("DIFFERENCE",x,y,*hit[i],*hit[j],"weight",k,f[k],g[k],flush=True)
                        break
                else:
                    for d in range(1,31):
                        for k in range(435,d-1,-1):
                            f[k] -= f[k-d]
                    equals.append((hit[i],hit[j]))
                    print("EQUAL",*hit[i],*hit[j],"numerator ascending",f,flush=True)
                tested += 1
        assert tested == joint_pairs
        stats[sh] = grouped,first_pairs,joint_pairs
        hist.update(shard_hist)
        durations.append(time.monotonic()-t0)
        print("SHARD",sh,"grouped",grouped,"q3_pairs",first_pairs,"joint_pairs",joint_pairs,
              "first_differences",sorted(shard_hist.items()),"complete",True,
              "elapsed",round(time.monotonic()-start,2),flush=True)

ng,nfirst,njoint = map(sum,zip(*stats.values()))
assert hist.total()+len(equals) == njoint
if len(stats)==16:
    assert ng==N
print("COMBINED shards",sorted(stats),"grouped",ng,"of",N,"q3_pairs",nfirst,
      "joint_pairs",njoint,"first_differences",sorted(hist.items()),
      "equal_pairs",equals,"D30",den,flush=True)
```
