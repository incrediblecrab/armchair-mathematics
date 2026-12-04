```python
import os, shutil, subprocess, sys, tempfile, time
from pathlib import Path
import numpy as np

start = time.monotonic()
w = Path("/home/runner/work/_temp/w/tree29-3llvt8rf")
cat = np.load(w / "catalog.npz", allow_pickle=False)
p = 2**61 - 1
lo, lead, tail = (cat[key].tolist() for key in ("lo", "lead", "tail"))
H = cat["H3"]
assert sys.byteorder == "little" and H.shape == (lo[15], 15)

# Encode a rooted tree by 1, its children in nondecreasing catalog-ID
# order, then 0. Each vertex thus uses exactly two bits.
code, forest = [], []
for k in range(1, 15):
    for i in range(lo[k], lo[k+1]):
        b = lead[i]
        if b == -1:
            f = 0
        else:
            f = (forest[tail[i]] << code[b].bit_length()) | code[b]
        forest.append(f)
        code.append((1 << (2*k-1)) | (f << 1))
assert len(set(code)) == len(code)
with (w/"input.bin").open("xb") as f:
    for arr in (np.array(lo, dtype="<u4"), np.array(code, dtype="<u8"), H,
                np.array([0] + [pow(1-3**j, -1, p) for j in range(1,30)], dtype="<u8")):
        arr.tofile(f)

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
using U=uint64_t;
using I=uint32_t;
using D=__uint128_t;
namespace fs=std::filesystem;
constexpr U P=(U(1)<<61)-1, N=5469566585ULL, B=U(1)<<23;
constexpr unsigned NB=256;
struct Row { U x[15]; };
struct Context { U end, forest; I first,k; Row weight; };
static_assert(sizeof(Context)==144);
I lo[16]; U mom[30]; std::vector<U> codes; std::vector<Row> H;
void check(bool b,const char* s){ if(!b)throw std::runtime_error(s); }
U red(D x){
    U r=(U(x)&P)+(U(x>>61)&P)+U(x>>122);
    r=(r&P)+(r>>61);
    return r>=P?r-P:r;
}
void input(){
    std::ifstream f("input.bin",std::ios::binary);
    f.exceptions(std::ios::badbit|std::ios::failbit);
    f.read((char*)lo,sizeof(lo)); codes.resize(lo[15]); H.resize(lo[15]);
    f.read((char*)codes.data(),codes.size()*8);
    f.read((char*)H.data(),H.size()*sizeof(Row)); f.read((char*)mom,sizeof(mom));
}
std::ofstream ctxout; U total=0, rows=0;
void contexts(int k,int rem,I lower,int deg,const U* a,U bits){
    if(!rem){
        I first=std::max(lo[k],lower);
        check(first<lo[k+1],"invalid largest branch interval");
        total+=lo[k+1]-first;
        Context c{total,bits,first,I(k),{}};
        for(int j=0;j<=k;j++){
            D acc=0;
            for(int i=0;i<=deg;i++)acc+=D(a[i])*mom[1+i+j];
            c.weight.x[j]=red(acc);
        }
        ctxout.write((char*)&c,sizeof(c)); ++rows;
        return;
    }
    for(int s=1;s<=std::min(k,rem);s++){
        if(rem!=s && rem<2*s)continue;
        for(I b=std::max(lo[s],lower);b<lo[s+1];b++){
            U v[29];
            for(int t=0;t<=deg+s;t++){
                D acc=0;
                for(int i=std::max(0,t-s);i<=std::min(deg,t);i++)
                    acc+=D(a[i])*H[b].x[t-i];
                v[t]=red(acc);
            }
            contexts(k,rem-s,b,deg+s,v,(bits<<(2*s))|codes[b]);
        }
    }
}
void prepare(){
    const U expected[]={1,14,300,6722,130812,1452935,9809476,41464285,
        119458625,302637885,537014838,830821035,1274970432,2351799225};
    ctxout.exceptions(std::ios::badbit|std::ios::failbit);
    ctxout.open("contexts.part",std::ios::binary);
    U one=1;
    for(int k=1;k<=14;k++){
        U prev=total;
        contexts(k,28-k,0,0,&one,0);
        check(total-prev==expected[k-1],"context census disagrees with multiset GF");
    }
    ctxout.close(); check(total==N,"wrong total");
    fs::rename("contexts.part","contexts.bin");
    std::cout<<"contexts "<<rows<<" trees "<<total<<std::endl;
}
const Context *cs=nullptr; size_t nc=0;
void load(){
    auto sz=fs::file_size("contexts.bin");
    check(sz && sz%sizeof(Context)==0,"context file size");
    int fd=open("contexts.bin",O_RDONLY); check(fd>=0,"open contexts");
    auto addr=mmap(nullptr,sz,PROT_READ,MAP_PRIVATE,fd,0); close(fd);
    check(addr!=MAP_FAILED,"mmap contexts"); cs=(const Context*)addr;
    nc=sz/sizeof(Context); check(cs[nc-1].end==N,"last context");
}
size_t lookup(U idx){
    check(idx<N,"tree index out of range");
    return std::upper_bound(cs,cs+nc,idx,[](U x,const Context& c){return x<c.end;})-cs;
}
U beginrow(size_t i){return i?cs[i-1].end:0;}
template<int K> void emit(const Row &w,I b,I end,U* out){
    for(;b<end;b++){
        D t=0;
        #pragma GCC unroll 16
        for(int j=0;j<=K;j++)t+=D(w.x[j])*H[b].x[j];
        *out++=red(t);
    }
}
using Fn=void(*)(const Row&,I,I,U*);
const Fn fns[]={nullptr,emit<1>,emit<2>,emit<3>,emit<4>,emit<5>,emit<6>,
    emit<7>,emit<8>,emit<9>,emit<10>,emit<11>,emit<12>,emit<13>,emit<14>};
void generate(U start,U end,U* out){
    size_t i=lookup(start);
    while(start<end){
        const auto& c=cs[i]; U n=std::min(end,c.end)-start;
        I b=c.first+I(start-beginrow(i));
        fns[c.k](c.weight,b,b+I(n),out);
        start+=n; out+=n; i++;
    }
}
void inspect(U idx){
    size_t i=lookup(idx); const auto& c=cs[i]; I b=c.first+I(idx-beginrow(i));
    U tree=(U(1)<<57)|((((c.forest<<(2*c.k))|codes[b])<<1));
    U r; generate(idx,idx+1,&r);
    std::cout<<idx<<" "<<tree<<" "<<r<<"\n";
}
std::string blockname(U n){return "block-"+std::to_string(n)+".bin";}
void batch(U first,U stop,double seconds){
    auto start=std::chrono::steady_clock::now();
    std::vector<U> raw(B), bins(B);
    for(U t=first;t<stop && t*B<N;t++){
        U a=t*B, n=std::min(N-a,B);
        auto path=blockname(t);
        if(fs::exists(path)){
            check(fs::file_size(path)==(n+NB+1)*8,"wrong existing block length");
            continue;
        }
        check(fs::space(".").available>U(8)*1024*1024*1024+(n+NB+1)*8,"disk headroom");
        generate(a,a+n,raw.data());
        std::array<U,NB+1> off{};
        for(U j=0;j<n;j++)++off[1+(raw[j]>>53)];
        for(unsigned j=0;j<NB;j++)off[j+1]+=off[j];
        check(off.back()==n,"bucket sum"); auto next=off;
        for(U j=0;j<n;j++){U r=raw[j]; bins[next[r>>53]++]=r;}
        std::ofstream out; out.exceptions(std::ios::badbit|std::ios::failbit);
        out.open(path+".part",std::ios::binary);
        out.write((char*)off.data(),sizeof(off)); out.write((char*)bins.data(),8*n);
        out.close(); fs::rename(path+".part",path);
        double elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
        if(t==first || t%32==31 || t+1==stop || elapsed>=seconds || (t+1)*B>=N)
            std::cout<<"completed block "<<t<<" end index "<<a+n<<" seconds "<<elapsed<<std::endl;
        if(elapsed>=seconds)break;
    }
}
int main(int argc,char** argv){
    try{
        check(argc>=2,"missing mode"); input(); std::string mode=argv[1];
        if(mode=="prepare"){prepare();return 0;}
        load();
        if(mode=="inspect"){for(int j=2;j<argc;j++)inspect(std::stoull(argv[j]));}
        else if(mode=="batch" && argc==5)batch(std::stoull(argv[2]),std::stoull(argv[3]),std::stod(argv[4]));
        else if(mode=="find" && argc>=4){
            U block=std::stoull(argv[2]),a=block*B; check(a<N,"bad block");
            std::vector<U> raw(std::min(N-a,B)), wanted;
            for(int j=3;j<argc;j++)wanted.push_back(std::stoull(argv[j]));
            generate(a,a+raw.size(),raw.data());
            for(size_t j=0;j<raw.size();j++)
                if(std::find(wanted.begin(),wanted.end(),raw[j])!=wanted.end())inspect(a+j);
        }else throw std::runtime_error("invalid arguments");
    }catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
}
'''
(w/"sweep.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","-march=native","sweep.cpp","-o","sweep"], cwd=w,check=True)
def run(*args, **kw):
    return subprocess.run(["./sweep",*map(str,args)], cwd=w, check=True, **kw)
run("prepare")

# Independently parse the actual parenthesis strings and use the original
# polynomial recurrence, without the catalog, linear weights or C++ arithmetic.
def reference(bits):
    it = iter(f"{bits:b}")
    def rooted():
        assert next(it) == "1"
        return body()
    def body():
        a = [0,1]
        while next(it) == "1":
            g,s = body()
            h = [s] + [-x for x in g[1:]]
            v = [0]*(len(a)+len(h)-1)
            for i,x in enumerate(a):
                for j,y in enumerate(h):
                    v[i+j] += x*y
            a = [x%p for x in v]
        return a,sum(x*pow(1-3**j,-1,p) for j,x in enumerate(a) if j)%p
    a,s = rooted()
    assert len(a)==30 and next(it,None) is None
    return s

N, B = 5469566585, 1<<23
rng = np.random.default_rng(20261203)
sample = [0,1,B-1,B,N-1,*map(int,rng.integers(0,N,size=96))]
seen = set()
for line in run("inspect",*sample,capture_output=True,text=True).stdout.splitlines():
    idx,bits,r = map(int,line.split())
    assert bits not in seen and reference(bits)==r
    seen.add(bits)
assert len(seen)==len(sample)
print("independent rooted evaluations matched:",len(sample),flush=True)
run("batch",0,64,100)
print("workspace",w,"elapsed",round(time.monotonic()-start,1),
      "free_disk_bytes",shutil.disk_usage(w).free,flush=True)
```
