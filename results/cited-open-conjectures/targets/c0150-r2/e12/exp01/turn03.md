```python
from math import comb, prod
from pathlib import Path
import os, shutil, subprocess, tempfile, time

p = 998244353
r, gf, counts, rows = [0], [1]+[0]*29, [0], [0]
for s in range(1,15):
    r.append(gf[s-1])
    old = gf
    gf = [sum(old[d-j*s]*comb(r[s]+j-1,j) for j in range(d//s+1))
          for d in range(30)]
    counts.append(gf[29]-old[29])
    rows.append(gf[29-s])
r.append(gf[14])
counts.append(comb(r[15]+1,2))
rows.append(r[15])
assert sum(counts) == 14830871802
den = tuple(prod(1-pow(q,k,p) for k in range(1,31))%p for q in (3,9))
assert den == (861180377,194505827)
print("rows and classes by largest detached limb, 15 being bicentroid:",
      list(zip(range(1,16),rows[1:],counts[1:])), "D30",den,flush=True)

# Self-contained: no files from another run are required. Stream one of 16
# disjoint q=3 residue shards; a joint tie cannot cross their boundaries.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <stdexcept>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif
using u=uint32_t; using U=uint64_t; using I=int64_t; using i32=int32_t;
constexpr u P=998244353; constexpr int T=128,NROW=64;
using Clock=std::chrono::steady_clock;
auto epoch=Clock::now();
double sec(){return std::chrono::duration<double>(Clock::now()-epoch).count();}
u power(u x,u e){U z=1;while(e){if(e&1)z=z*x%P;x=U(x)*x%P;e>>=1;}return z;}
u ell[2][31],ker[2][16][31];
struct Poly{u v[2][31]{};};
struct Tree{Poly f,h;U code;int mx,last;};
std::vector<Tree> cat[16];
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
        for(int k=1;k<=30;k++)ell[a][k]=power((P+1-power(a?9:3,k))%P,P-2);
        for(int k=1;k<=15;k++)for(int i=1;i+k<=30;i++)
            ker[a][k][i]=(U(ell[a][i])*ell[a][k]+P-ell[a][i+k])%P*(U(1)<<32)%P;
    }
    for(int n=1;n<=15;n++){
        auto add=[&](const Poly& f,U code,int mx,int last){
            Tree t{f,{},code,mx,last};
            for(int a=0;a<2;a++){
                U z=0;for(int k=1;k<=n;k++){u x=f.v[a][k];z+=U(x)*ell[a][k];t.h.v[a][k]=x?P-x:0;}
                t.h.v[a][0]=z%P;
            }
            cat[n].push_back(t);
        };
        if(n==1){Poly f;f.v[0][1]=f.v[1][1]=1;add(f,2,0,0);}
        for(int s=1;s<n;s++)for(auto& b:cat[n-s])if(b.mx<=s)
            for(int j=(b.mx==s?b.last:0);j<(int)cat[s].size();j++){
                auto& t=cat[s][j];
                add(attach(b.f,n-s,t.h,s),(((b.code>>1)<<(2*s))|t.code)<<1,s,j);
            }
    }
}
i32 center(u x){return x>P/2?i32(x)-i32(P):i32(x);}
// Signed Montgomery reduction. Inputs are sums of <=15 centered products.
// x-t*P is exactly divisible by 2^32, and its magnitude is <2^63.
inline u reduce(I x){
    i32 t=i32(u(x)*(u(2)-P));
    I y=(x-I(t)*P)/(I(1)<<32)+2*I(P);
    if(y>=2*I(P))y-=2*I(P);
    if(y>=P)y-=P;
    return u(y);
}
struct Meta{U rank,code;u s,j;};
struct Row{Meta m;i32 w[2][15];};
struct Rec{u x,y,id;}; // x=4*q3+high two rank bits
static_assert(sizeof(Rec)==12);
std::vector<Row> batch;
std::vector<i32> c3,c9;
U total=0,nmeta=0,kept=0;int S,nc,shard;
FILE *mf,*files[256]{};
std::vector<Rec> buffs[256],local[2];
int shape[30];
void writeall(FILE* f,const void* p,size_t s,size_t n){
    if(fwrite(p,s,n,f)!=n)throw std::runtime_error("short write");
}
void flushbin(int b){
    auto& v=buffs[b];if(v.empty())return;
    if(!files[b]){files[b]=tmpfile();if(!files[b])throw std::runtime_error("tmpfile");}
    writeall(files[b],v.data(),sizeof(Rec),v.size());v.clear();
}
template<int D> void calc(){
    const int tiles=(nc+T-1)/T;
    local[0].clear();local[1].clear();
    #pragma omp parallel for num_threads(2) schedule(static) if(tiles>=8)
    for(int tile=0;tile<tiles;tile++){
        int tid=0;
        #ifdef _OPENMP
        tid=omp_get_thread_num();
        #endif
        const int base=tile*T,hi=std::min(T,nc-base);
        const auto* c=c3.data()+size_t(base)*D;
        for(auto& row:batch){
            int lo=std::max(0,int(row.m.j)-base);if(lo>=hi)continue;
            alignas(64) I z[T]{};
            for(int k=0;k<D;k++){
                I w=row.w[0][k];
                #pragma omp simd
                for(int l=0;l<T;l++)z[l]+=w*c[k*T+l];
            }
            alignas(64) u xx[T];
            #pragma omp simd
            for(int l=0;l<T;l++)xx[l]=reduce(z[l]);
            for(int l=lo;l<hi;l++)if((xx[l]&15u)==u(shard)){
                int j=base+l;
                const auto* v=c9.data()+size_t(j)*D;
                I y=0;for(int k=0;k<D;k++)y+=I(row.w[1][k])*v[k];
                U rank=row.m.rank+j-row.m.j;
                local[tid].push_back({u((xx[l]<<2)|(rank>>32)),reduce(y),u(rank)});
            }
        }
    }
    for(auto& a:local){
        kept+=a.size();
        for(auto rec:a){int b=rec.x>>24;auto& v=buffs[b];v.push_back(rec);if(v.size()==4096)flushbin(b);}
    }
}
struct Limit{};
void runbatch(){
    if(batch.empty())return;
    #define CASE(d) case d:calc<d>();break;
    switch(S){CASE(1) CASE(2) CASE(3) CASE(4) CASE(5) CASE(6) CASE(7) CASE(8)
        CASE(9) CASE(10) CASE(11) CASE(12) CASE(13) CASE(14) CASE(15)}
    for(auto& r:batch)writeall(mf,&r.m,sizeof(Meta),1);
    nmeta+=batch.size();batch.clear();
    static double next=20;
    if(sec()>next){printf("progress s=%d ranks=%llu retained=%llu seconds=%.1f\n",
        S,(unsigned long long)total,(unsigned long long)kept,sec());fflush(stdout);next=sec()+30;}
    if(sec()>218)throw Limit{};
}
void emit(const Poly& f,int b,U code,int j){
    Row row{};row.m={total,code,u(S),u(j)};
    for(int a=0;a<2;a++)for(int k=1;k<=S;k++){
        U x=0;
        for(int i=1;i<=std::min(16,b);i++)x+=U(f.v[a][i])*ker[a][k][i];
        if(b>16){x%=P;for(int i=17;i<=b;i++)x+=U(f.v[a][i])*ker[a][k][i];}
        row.w[a][k-1]=center(x%P);
    }
    if(batch.empty()&&j<nc){
        // Independently check the two dot products against the equal-root subtraction.
        for(int a=0;a<2;a++){
            auto& g=cat[S][j].f;U sf=0,sg=0,cross=0;I dot=0;
            for(int i=1;i<=b;i++)sf=(sf+U(f.v[a][i])*ell[a][i])%P;
            for(int k=1;k<=S;k++){
                sg=(sg+U(g.v[a][k])*ell[a][k])%P;
                dot+=I(row.w[a][k-1])*center(g.v[a][k]);
                U z=0;for(int i=1;i<=b;i++)z=(z+U(f.v[a][i])*ell[a][i+k])%P;
                cross=(cross+z*g.v[a][k])%P;
            }
            assert(reduce(dot)==(sf*sg+P-cross)%P);
        }
    }
    batch.push_back(row);total+=nc-j;if(batch.size()==NROW)runbatch();
}
void assign(int d,int len,const Poly& f,int b,U code,int prev){
    if(d==len){emit(f,b,code<<1,d&&shape[d-1]==S?prev:0);return;}
    int s=shape[d];
    for(int j=d&&shape[d-1]==s?prev:0;j<(int)cat[s].size();j++){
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
void decode(U rank){
    U lo=0,hi=nmeta;Meta m;
    auto read=[&](U i){if(fseeko(mf,i*sizeof(Meta),SEEK_SET)||fread(&m,sizeof(m),1,mf)!=1)
        throw std::runtime_error("rank metadata read");};
    while(lo+1<hi){U mid=(lo+hi)/2;read(mid);if(m.rank<=rank)lo=mid;else hi=mid;}
    read(lo);U j=m.j+rank-m.rank;assert(j<cat[m.s].size());
    printf(" %llu %llu",(unsigned long long)m.code,(unsigned long long)cat[m.s][j].code);
}
int main(int argc,char**argv){
    if(argc!=17)return 2;shard=atoi(argv[1]);init();mf=tmpfile();assert(mf);
    batch.reserve(NROW);
    try{
        for(S=15;S;S--){
            U before=total;nc=cat[S].size();
            c3.assign(size_t((nc+T-1)/T)*T*S,0);c9.resize(size_t(nc)*S);
            for(int j=0;j<nc;j++)for(int k=0;k<S;k++){
                c3[(size_t(j/T)*S+k)*T+j%T]=center(cat[S][j].f.v[0][k+1]);
                c9[size_t(j)*S+k]=center(cat[S][j].f.v[1][k+1]);
            }
            if(S==15){for(int i=0;i<nc;i++)emit(cat[S][i].f,15,cat[S][i].code,i);}
            else profiles(29-S,1,0);
            runbatch();assert(total-before==strtoull(argv[S+1],nullptr,10));
            printf("finished s=%d ranks=%llu sec=%.1f\n",S,(unsigned long long)total,sec());fflush(stdout);
        }
    }catch(Limit&){}
    assert(batch.empty());fflush(mf);for(int b=0;b<256;b++)flushbin(b);
    printf("generated %llu retained %llu shard %d seconds %.2f\n",
        (unsigned long long)total,(unsigned long long)kept,shard,sec());fflush(stdout);
    U first=0,joint=0,checked=0;int bins=0;
    for(int b=0;b<256;b++)if(files[b]){
        FILE* file=files[b];off_t bytes=ftello(file);assert(bytes>=0&&bytes%sizeof(Rec)==0);
        std::vector<Rec> v(bytes/sizeof(Rec)),w(v.size());
        rewind(file);if(fread(v.data(),sizeof(Rec),v.size(),file)!=v.size())return 3;
        fclose(file);
        // High q3 bits are fixed by b, low four by shard. Sort its other 18 bits.
        for(int shift:{6,15}){
            std::array<size_t,512> h{};for(auto e:v)++h[(e.x>>shift)&511];
            size_t pos=0;for(auto& x:h){size_t old=x;x=pos;pos+=old;}
            for(auto e:v)w[h[(e.x>>shift)&511]++]=e;
            v.swap(w);
        }
        for(size_t a=0;a<v.size();){
            size_t e=a+1;while(e<v.size()&&(v[e].x>>2)==(v[a].x>>2))++e;
            first+=U(e-a)*(e-a-1)/2;
            for(size_t i=a;i<e;i++)for(size_t j=a;j<i;j++)if(v[i].y==v[j].y){
                joint++;printf("TIE %u %u",v[i].x>>2,v[i].y);
                for(auto l:{i,j})decode((U(v[l].x&3)<<32)|v[l].id);
                printf("\n");fflush(stdout);
            }
            a=e;
        }
        checked+=v.size();bins=b+1;
        if(sec()>269)break;
    }
    printf("RESULT ranks=%llu kept=%llu grouped=%llu q3_pairs=%llu joint_pairs=%llu high_bins_below=%d sec=%.2f\n",
        (unsigned long long)total,(unsigned long long)kept,(unsigned long long)checked,
        (unsigned long long)first,(unsigned long long)joint,bins,sec());
}
'''
def children(code):
    stack = []
    for bit in bin(code)[2:]:
        if bit == "1":
            stack.append([])
        else:
            t = tuple(stack.pop())
            if not stack:
                return t
            stack[-1].append(t)
    raise ValueError("unbalanced code")

def coeffs(tree,w):
    from functools import cache
    bits = comb(30+w,30).bit_length()+1
    mask = (1 << ((w+1)*bits))-1
    @cache
    def dp(t):
        hs = [dp(x) for x in t]
        f = []
        for c in range(w+1):
            v = 1 << (bits*c)
            for h in hs:
                v = (v*h[c]) & mask
            f.append(v)
        z = sum(f)
        return tuple(z-v for v in f)
    z = sum(dp(tree))//w
    return [(z >> (bits*k)) & ((1<<bits)-1) for k in range(w+1)]

with tempfile.TemporaryDirectory(prefix="ps30-shard-",dir=".") as name:
    wd=Path(name).resolve()
    assert shutil.disk_usage(wd).free > 18*2**30
    (wd/"s.cpp").write_text(src)
    cc=shutil.which("c++")
    assert cc
    cmd=[cc,"-std=c++17","-O3","-march=native","s.cpp","-o","s"]
    if subprocess.run(cmd+["-fopenmp"],cwd=wd,stderr=subprocess.PIPE).returncode:
        subprocess.run(cmd,cwd=wd,check=True)
    env=dict(os.environ,TMPDIR=str(wd),OMP_NUM_THREADS="2")
    with subprocess.Popen(["./s","0",*map(str,counts[1:])],cwd=wd,env=env,
                          stdout=subprocess.PIPE,text=True) as proc:
        for line in proc.stdout:
            print(line.rstrip(),flush=True)
            if not line.startswith("TIE "):
                continue
            x,y,a,b,c,d=map(int,line.split()[1:])
            t=children(a)+(children(b),)
            u=children(c)+(children(d),)
            for w in (16,32,64,128,256,435):
                v,h=coeffs(t,w),coeffs(u,w)
                k=next((i for i in range(w+1) if v[i]!=h[i]),None)
                if k is not None:
                    print("DIFFERENCE",x,y,k,v[k],h[k],flush=True)
                    break
            else:
                for j in range(1,31):
                    for k in range(435,j-1,-1):
                        v[k]-=v[k-j]
                print("EQUAL numerator ascending",v,flush=True)
        assert proc.wait()==0
```
