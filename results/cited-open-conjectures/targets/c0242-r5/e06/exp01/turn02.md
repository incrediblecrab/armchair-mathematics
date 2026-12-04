```python
import base64, zlib, hashlib, shutil, tempfile, subprocess, time
from pathlib import Path
from collections import Counter

prior = b"c-qxh(Gr9p2u$ezf0?th=DH~n1-FT3)Ma-;U6xa%jt~*bkq}W%B0I7Y?8SFoJ)_`*Nz!U585p|1b!vR$aKtHh1RHZj?zLdXu<@rnJ;PP+*~ppT;!~}9N;f%JL3lu$1D33jog<xpH?FkxPjVW`)f+pp?XS8tyE9hKW0-(FID5Wp(D1-T&gc>i`ERJh^jBWrJJ54G0GV#cA6>B3bxobflJ&Ou{T-P7R@f$$X4!3jMR}&_6dLb$1CF+nW3Y_ehF&3YZ}Ix+eEE1(-P4IMfBZkZORKN"
depth = bytearray(zlib.decompress(base64.b85decode(prior)))
assert hashlib.sha256(depth).hexdigest() == "046fb78cb5ad27fc22627784e68087764f90f60b2785152bc94497ded0037bb6"

src = r'''
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <vector>
using namespace std;
using U = uint64_t;
const int n=8203, endk=4098;
U pack(int u,int v) { return U(uint32_t(u))+(U(uint32_t(v))<<32); }
int mod(long long x,int p) { int r=x%p; return r<0?r+p:r; }
bool prime(int p) { for(int i=2;i*i<=p;++i) if(p%i==0)return false; return true; }

// Each base-three digit is a_k+1. Six-digit tables give both unmodded
// digit sums, packed in separate 32-bit lanes (each sum is < 2*n*n).
struct Block {
    U size=1;
    vector<vector<U>> tab;
    Block(const vector<U>& w,int l,int r) {
        for(int i=l;i<r;i+=6) {
            vector<U> f{0};
            for(int k=i;k<min(i+6,r);++k) {
                int s=f.size(); f.resize(3*s);
                for(int j=0;j<s;++j) {
                    f[j+s]=f[j]+w[k]; f[j+2*s]=f[j+s]+w[k];
                }
                size*=3;
            }
            tab.push_back(move(f));
        }
    }
    U sum(U code) const {
        U v=0;
        for(auto& f:tab) { v+=f[code%729]; code/=729; }
        return v;
    }
};

struct Stage {
    int p, cut, lo, hi;
    U base;
    vector<Block> blocks;
    vector<int> head, link, keys;
    bool direct;
    int mask;
    int key(U v,bool neg) const {
        int x=uint32_t(v)%p,y=uint32_t(v>>32)%p;
        if(neg) { if(x)x=p-x; if(y)y=p-y; }
        return x*p+y;
    }
    int bucket(int k) const { return direct?k:(k&mask); }
    Stage(int prime,int t,const vector<int>& ends,int last,long double est):p(prime) {
        hi=last+1; lo=ends.back(); int r=hi-lo;
        int s=min({r,15,max(0,int(floor((r+logl(est)/logl(3.L))/2+.49999999L)))});
        cut=hi-s;
        vector<int> inv(hi,1);
        vector<U> w(hi);
        int b=1;
        for(int k=0;k<hi;++k) {
            if(k) {
                if(k>=2) inv[k]=p-int((long long)(p/k)*inv[p%k]%p);
                b=mod(-(long long)b*(n-k+1)*inv[k],p);
            }
            w[k]=pack(b,mod((long long)b*((long long)k*(k-n)/2),p));
        }
        long long u=uint32_t(w[t]),v=uint32_t(w[t]>>32);
        for(int k=t+1;k<hi;++k) { u-=uint32_t(w[k]); v-=uint32_t(w[k]>>32); }
        base=pack(mod(u,p),mod(v,p));
        for(size_t j=1;j<ends.size();++j) blocks.emplace_back(w,ends[j-1],ends[j]);
        blocks.emplace_back(w,lo,cut); blocks.emplace_back(w,cut,hi);
        auto& right=blocks.back();
        int m=int(right.size),cap=1; while(cap<2*m)cap*=2;
        direct=p*p<=cap+2*m;
        head.assign(direct?p*p:cap,-1); mask=cap-1;
        link.resize(m); if(!direct)keys.resize(m);
        for(int j=0;j<m;++j) {
            int k=key(right.sum(j),false),i=bucket(k);
            if(!direct)keys[j]=k;
            link[j]=head[i]; head[i]=j;
        }
    }
};

vector<unique_ptr<Stage>> stages;
vector<U> digits;
int target,t;
bool full,found;
bool visit(int d) {
    auto& g=*stages[d];
    U v=g.base;
    for(int j=0;j<2*d;++j) v+=g.blocks[j].sum(digits[j]);
    auto& left=g.blocks[2*d];
    for(U i=0;i<left.size;++i) {
        int k=g.key(v+left.sum(i),true);
        digits[2*d]=i;
        for(int j=g.head[g.bucket(k)];j!=-1;j=g.link[j]) {
            if(!g.direct && g.keys[j]!=k)continue;
            digits[2*d+1]=j;
            if(d+1<target) { if(visit(d+1))return true; }
            else if(!full) return true;
            else {
                found=true;
                cout<<"FULL "<<t<<" 1";
                for(int z=0;z<target;++z) for(int m=0;m<2;++m) {
                    auto& s=*stages[z];
                    U a=digits[2*z+m];
                    int len=m?s.hi-s.cut:s.cut-s.lo;
                    while(len--) { cout<<" "<<(int(a%3)-1); a/=3; }
                }
                cout<<endl;
            }
        }
    }
    return false;
}

int solve(int first) {
    t=first; stages.clear(); digits.clear();
    vector<int> ps,ends{t+1};
    for(int p=n-t;p>n/2;--p) if(prime(p))ps.push_back(p);
    ps.push_back(8209);
    long double est=1;
    for(int p:ps) {
        int last=p==8209?endk:min(endk,n-p);
        int r=last+1-ends.back(); assert(r>=0);
        stages.emplace_back(new Stage(p,t,ends,last,est));
        ends.push_back(stages.back()->cut); ends.push_back(last+1);
        target=stages.size(); digits.resize(2*target);
        full=(p==8209); found=false;
        if(!visit(0))return full&&found?254:target;
        est=max(1.L,min(1.e20L,est*powl(3.L,r)/(p*p)));
    }
    abort();
}
int main(int argc,char**argv) {
    for(int j=1;j<argc;++j) {
        int i=atoi(argv[j]),d=solve(i);
        cout<<i<<" "<<d<<endl;
    }
}
'''
compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
print("native compiler:",bool(compiler),flush=True)
if compiler:
    start=time.monotonic()
    with tempfile.TemporaryDirectory() as td:
        cpp=Path(td)/"join.cpp"; exe=Path(td)/"join"
        cpp.write_text(src)
        subprocess.run([compiler,"-std=c++17","-O3",str(cpp),"-o",str(exe)],check=True)
        controls=[13,4098]+[t for t in range(13,4099) if depth[t] in (3,4)]
        check=subprocess.check_output([str(exe),*map(str,controls)],text=True)
        assert [tuple(map(int,s.split())) for s in check.splitlines()]==[(t,depth[t]) for t in controls]
        deferred=[t for t,x in enumerate(depth) if x==255]
        times=[]
        for t in deferred:
            if time.monotonic()-start>252: break
            tick=time.monotonic()
            try:
                out=subprocess.check_output([str(exe),str(t)],text=True,timeout=22)
            except subprocess.TimeoutExpired:
                print("deferred on time",t,flush=True)
                continue
            lines=out.splitlines()
            for s in lines[:-1]:
                print(s,flush=True)
            tt,d=map(int,lines[-1].split()); assert tt==t and 1<=d<=254
            depth[t]=d; times.append((round(time.monotonic()-tick,2),t,d))
        print("controls:",len(controls),"newly completed:",len(times),"slowest:",sorted(times,reverse=True)[:10])
    print("depth histogram:",sorted(Counter(depth).items()))
    print("remaining:",[t for t,d in enumerate(depth) if d==255])
    print("indices at depth >=4:",[(t,d) for t,d in enumerate(depth) if 4<=d<254])
    print("depths zlib/base85:",base64.b85encode(zlib.compress(depth,9)).decode())
    print("depths sha256:",hashlib.sha256(depth).hexdigest())
```
