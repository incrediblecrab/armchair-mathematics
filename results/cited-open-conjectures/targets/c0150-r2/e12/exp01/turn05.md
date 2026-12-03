```python
from functools import cache
from math import comb, prod
from pathlib import Path
import shutil
import subprocess
import tempfile

first_shard, last_shard = 4, 5
P = 998244353
L = [[0] + [pow((1-pow(q,k,P)) % P, -1, P) for k in range(1,31)] for q in (3,9)]
den = tuple(prod(1-pow(q,k,P) for k in range(1,31)) % P for q in (3,9))
assert den == (861180377, 194505827)

gf = [1]+[0]*29
counts = []
for s in range(1,15):
    old = gf
    r = old[s-1]
    gf = [sum(old[d-s*j]*comb(r+j-1,j) for j in range(d//s+1)) for d in range(30)]
    counts.append(gf[29]-old[29])
counts.append(comb(gf[14]+1,2))
assert sum(counts) == 14830871802

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif
using u=uint32_t; using U=uint64_t; using i=int32_t; using I=int64_t;
constexpr u P=998244353;
constexpr int T=128;
auto epoch=std::chrono::steady_clock::now();
double sec(){return std::chrono::duration<double>(std::chrono::steady_clock::now()-epoch).count();}
u pw(u x,u e){U z=1;while(e){if(e&1)z=z*x%P;x=U(x)*x%P;e>>=1;}return z;}
u L[2][31],K[2][16][31];
struct Poly{u v[2][31]{};};
struct Tree{Poly f,h;U code;int mx,last;};
std::vector<Tree> cat[16];
Poly add(const Poly& f,int b,const Poly& h,int s){
    Poly g;
    for(int a=0;a<2;a++)for(int k=1;k<=s+b;k++){
        U z=0;
        for(int j=std::max(0,k-b);j<=std::min(s,k-1);j++)z+=U(f.v[a][k-j])*h.v[a][j];
        g.v[a][k]=z%P;
    }
    return g;
}
i center(u x){return x>P/2?i(x)-i(P):i(x);}
inline u red(I x){
    i t=i(u(x)*u(2-P));
    I y=(x-I(t)*P)/(I(1)<<32)+2*I(P);
    if(y>=2*I(P))y-=2*I(P);if(y>=P)y-=P;
    return u(y);
}
void init(){
    for(int a=0;a<2;a++){
        for(int k=1;k<=30;k++)L[a][k]=pw((P+1-pw(a?9:3,k))%P,P-2);
        for(int k=1;k<=15;k++)for(int j=1;k+j<=30;j++)
            K[a][k][j]=(U(L[a][k])*L[a][j]+P-L[a][k+j])%P*(U(1)<<32)%P;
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
                save(add(b.f,n-s,t.h,s),(((b.code>>1)<<(2*s))|t.code)<<1,s,j);
            }
    }
    assert(cat[15].size()==87811);
}
struct Meta{U off,code;u s,j;};
struct Row{Meta m;i w[2][15];};
struct Rec{u x,y,id;};
static_assert(sizeof(Rec)==12);
std::vector<Row> batch;
std::vector<i> c3,c9;
std::vector<Rec> buf[256],local[2];
FILE *mf,*files[256]{};
int S,nc,shape[30],firstShard,lastShard;
U total=0,nmeta=0,kept=0;
void write(FILE* f,const void* x,size_t bytes,size_t n){
    if(fwrite(x,bytes,n,f)!=n)throw std::runtime_error("short write");
}
void flush(int b){
    auto& v=buf[b];if(v.empty())return;
    if(!files[b]){
        char name[16];snprintf(name,sizeof(name),"bin%d",b);files[b]=fopen(name,"w+b");
        if(!files[b])throw std::runtime_error("cannot open bin");
    }
    write(files[b],v.data(),sizeof(Rec),v.size());v.clear();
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
            int lo=std::max(0,int(row.m.j)-base);if(lo>=hi)continue;
            alignas(64) I z[T]{};
            for(int k=0;k<D;k++){
                I w=row.w[0][k];
                #pragma omp simd
                for(int l=0;l<T;l++)z[l]+=w*c[k*T+l];
            }
            alignas(64) u xx[T];
            #pragma omp simd
            for(int l=0;l<T;l++)xx[l]=red(z[l]);
            for(int l=lo;l<hi;l++){
                int shard=xx[l]&15;
                if(shard<firstShard||shard>lastShard)continue;
                int j=base+l;const auto* v=c9.data()+size_t(j)*D;
                I y=0;for(int k=0;k<D;k++)y+=I(row.w[1][k])*v[k];
                U rank=row.m.off+j-row.m.j;
                local[tid].push_back({u((xx[l]<<2)|(rank>>32)),red(y),u(rank)});
            }
        }
    }
    for(auto& a:local){
        kept+=a.size();
        for(auto e:a){int b=e.x>>24;auto& v=buf[b];v.push_back(e);if(v.size()==4096)flush(b);}
    }
}
void run(){
    if(batch.empty())return;
    #define CASE(d) case d:calc<d>();break;
    switch(S){CASE(1) CASE(2) CASE(3) CASE(4) CASE(5) CASE(6) CASE(7) CASE(8)
              CASE(9) CASE(10) CASE(11) CASE(12) CASE(13) CASE(14) CASE(15)}
    for(auto& r:batch)write(mf,&r.m,sizeof(Meta),1);
    nmeta+=batch.size();batch.clear();
}
void emit(const Poly& f,int b,U code,int j){
    Row r{};r.m={total,code,u(S),u(j)};
    for(int a=0;a<2;a++)for(int k=1;k<=S;k++){
        U x=0;for(int h=1;h<=std::min(16,b);h++)x+=U(f.v[a][h])*K[a][k][h];
        if(b>16){x%=P;for(int h=17;h<=b;h++)x+=U(f.v[a][h])*K[a][k][h];}
        r.w[a][k-1]=center(x%P);
    }
    batch.push_back(r);total+=nc-j;if(batch.size()==64)run();
}
void assign(int d,int len,const Poly& f,int b,U code,int prev){
    if(d==len){emit(f,b,code<<1,d&&shape[d-1]==S?prev:0);return;}
    int s=shape[d];
    for(int j=d&&shape[d-1]==s?prev:0;j<int(cat[s].size());j++){
        auto& t=cat[s][j];
        assign(d+1,len,add(f,b,t.h,s),b+s,(code<<(2*s))|t.code,j);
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
    auto read=[&](U k){if(fseeko(mf,k*sizeof(Meta),SEEK_SET)||fread(&m,sizeof(m),1,mf)!=1)
        throw std::runtime_error("rank metadata read");};
    while(lo+1<hi){U mid=(lo+hi)/2;read(mid);if(m.off<=rank)lo=mid;else hi=mid;}
    read(lo);U j=m.j+rank-m.off;assert(j<cat[m.s].size());
    printf(" %llu %llu",(unsigned long long)m.code,(unsigned long long)cat[m.s][j].code);
}
int main(int argc,char** argv){
    assert(argc==18);firstShard=atoi(argv[1]);lastShard=atoi(argv[2]);
    init();mf=fopen("rows","w+b");assert(mf);batch.reserve(64);
    for(S=15;S;S--){
        U before=total;nc=cat[S].size();
        c3.assign(size_t((nc+T-1)/T)*T*S,0);c9.resize(size_t(nc)*S);
        for(int j=0;j<nc;j++)for(int k=0;k<S;k++){
            c3[(size_t(j/T)*S+k)*T+j%T]=center(cat[S][j].f.v[0][k+1]);
            c9[size_t(j)*S+k]=center(cat[S][j].f.v[1][k+1]);
        }
        if(S==15){for(int j=0;j<nc;j++)emit(cat[S][j].f,15,cat[S][j].code,j);}
        else profiles(29-S,1,0);
        run();assert(total-before==strtoull(argv[S+2],nullptr,10));
    }
    assert(total==14830871802ULL);for(int b=0;b<256;b++)flush(b);
    if(fflush(mf))return 2;
    printf("generated %llu retained %llu sec=%.2f\n",(unsigned long long)total,(unsigned long long)kept,sec());fflush(stdout);
    U checked[16]{},first[16]{},joint[16]{};
    for(int b=0;b<256;b++)if(files[b]){
        FILE* file=files[b];off_t bytes=ftello(file);assert(bytes>=0&&bytes%sizeof(Rec)==0);
        std::vector<Rec> v(bytes/sizeof(Rec)),w(v.size());
        rewind(file);if(fread(v.data(),sizeof(Rec),v.size(),file)!=v.size())return 3;
        fclose(file);char name[16];snprintf(name,sizeof(name),"bin%d",b);remove(name);
        for(int shift:{2,13}){
            std::array<size_t,2048> h{};for(auto e:v)++h[(e.x>>shift)&2047];
            size_t pos=0;for(auto& x:h){size_t old=x;x=pos;pos+=old;}
            for(auto e:v)w[h[(e.x>>shift)&2047]++]=e;
            v.swap(w);
        }
        for(size_t a=0;a<v.size();){
            size_t e=a+1;u x=v[a].x>>2;while(e<v.size()&&(v[e].x>>2)==x)++e;
            int sh=x&15;checked[sh]+=e-a;first[sh]+=U(e-a)*(e-a-1)/2;
            for(size_t h=a;h<e;h++)for(size_t j=a;j<h;j++)if(v[h].y==v[j].y){
                joint[sh]++;printf("TIE %u %u",x,v[h].y);
                for(auto l:{h,j})decode((U(v[l].x&3)<<32)|v[l].id);
                printf("\n");fflush(stdout);
            }
            a=e;
        }
    }
    U grouped=0;
    for(int sh=firstShard;sh<=lastShard;sh++){
        grouped+=checked[sh];
        printf("SHARD %d grouped=%llu q3_pairs=%llu joint_pairs=%llu\n",sh,
          (unsigned long long)checked[sh],(unsigned long long)first[sh],(unsigned long long)joint[sh]);
    }
    assert(grouped==kept);
    printf("RESULT complete=1 grouped=%llu seconds=%.2f\n",(unsigned long long)grouped,sec());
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
    def visit(t,parent):
        v = len(adj)
        adj.append([])
        if parent >= 0:
            adj[v].append(parent)
            adj[parent].append(v)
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

with tempfile.TemporaryDirectory(prefix="ps30-",dir=".") as name:
    wd = Path(name).resolve()
    assert shutil.disk_usage(wd).free > (last_shard-first_shard+1)*24*2**30
    (wd/"s.cpp").write_text(src)
    cmd = [shutil.which("c++") or "c++","-std=c++17","-O3","-march=native","s.cpp","-o","s"]
    if subprocess.run(cmd+["-fopenmp"],cwd=wd,stderr=subprocess.PIPE).returncode:
        subprocess.run(cmd,cwd=wd,check=True)
    tested = reported = 0
    with subprocess.Popen(["./s",str(first_shard),str(last_shard),*map(str,counts)],
                          cwd=wd,stdout=subprocess.PIPE,text=True) as proc:
        for line in proc.stdout:
            print(line.rstrip(),flush=True)
            if line.startswith("SHARD "):
                reported += int(line.split("joint_pairs=")[1])
            if not line.startswith("TIE "):
                continue
            x,y,a,b,c,d = map(int,line.split()[1:])
            t = tree(a)+(tree(b),)
            u = tree(c)+(tree(d),)
            assert canonical(t) != canonical(u)
            assert tuple(field(t,k) for k in (0,1)) == (x,y) == tuple(field(u,k) for k in (0,1))
            for w in (16,32,64,128,256,435):
                v,h = coefficients(t,w),coefficients(u,w)
                k = next((k for k in range(w+1) if v[k]!=h[k]),None)
                if k is not None:
                    print("DIFFERENCE",x,y,k,v[k],h[k],flush=True)
                    break
            else:
                for j in range(1,31):
                    for k in range(435,j-1,-1):
                        v[k] -= v[k-j]
                print("EQUAL",a,b,c,d,"numerator ascending",v,flush=True)
            tested += 1
        assert proc.wait()==0 and tested==reported
```
