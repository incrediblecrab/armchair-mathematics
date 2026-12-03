```python
import os
import shutil
import subprocess
import tempfile
from pathlib import Path
from sympy import primerange

# Stream large matched frontiers directly into the next prime(s).
# A segment stores consecutive trits least-significant first in base 3.
src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <memory>
#include <vector>
using namespace std;
using U = uint32_t;
using Count = uint64_t;
struct Seg { int start; U code; };
using Path = vector<Seg>;
constexpr int n = 8200;
const auto started = chrono::steady_clock::now();
double elapsed() { return chrono::duration<double>(chrono::steady_clock::now()-started).count(); }

U add2(U a,U b,int p) {
    int x=int(a&65535)+int(b&65535), y=int(a>>16)+int(b>>16);
    return U(x-(x>=p?p:0)) | (U(y-(y>=p?p:0))<<16);
}
U sub2(U a,U b,int p) {
    int x=int(a&65535)-int(b&65535), y=int(a>>16)-int(b>>16);
    return U(x+(x<0?p:0)) | (U(y+(y<0?p:0))<<16);
}
struct Plan { int p,old,L; double queries; };
struct Stage {
    int p,old,t,L,R,lo,base,shift;
    bool direct;
    vector<U> w,key,rl,rh;
    vector<int> head,link;
    vector<array<U,243>> tab;
    Count hits=0, queries=0;
    vector<U> sums(int start,int len) {
        size_t N=1;
        for(int i=0;i<len;i++) N*=3;
        vector<U> out(N);
        size_t k=1;
        for(int j=0;j<len;j++,k*=3) {
            U b=w[start+j], c=add2(b,b,p);
            for(size_t i=0;i<k;i++) {
                out[i+k]=add2(out[i],b,p);
                out[i+2*k]=add2(out[i],c,p);
            }
        }
        return out;
    }
    U bucket(U a) const {
        return direct ? (a>>16)*p+(a&65535) : (a*U(2654435761u))>>shift;
    }
    Stage(Plan s,int first):p(s.p),old(s.old),t(n-p),L(s.L),R(t+1-old-L),
        lo(min(8,R)),base(first),shift(0),direct(p<6000 && L>=13 && s.queries>15000000) {
        w.resize(t+1);
        vector<int> inv(t+2); inv[1]=1;
        for(int i=2;i<=t;i++) inv[i]=p-int(int64_t(p/i)*inv[p%i]%p);
        int b=1;
        for(int k=0;k<=t;k++) {
            int d=t-2*k;
            w[k]=U(b) | (U(int64_t(b)*(d*d%p)%p)<<16);
            if(k<t) b=p-int(int64_t(b)*(t-k)%p*inv[k+1]%p);
        }
        tab.resize(old-base);
        for(int k=base;k<old;k++) {
            auto &a=tab[k-base];
            a[0]=0;
            for(int j=0,len=1;j<5;j++,len*=3) {
                U x=k+j<old?w[k+j]:0;
                for(int i=0;i<len;i++) {
                    a[i+len]=add2(a[i],x,p);
                    a[i+2*len]=add2(a[i+len],x,p);
                }
            }
        }
        key=sums(old,L);
        int bits=1; while((1u<<bits)<key.size()) ++bits;
        shift=32-bits;
        head.assign(direct?U(p*p):(1u<<bits),-1);
        link.resize(key.size());
        for(int i=0;i<int(key.size());i++) {
            U bkt=bucket(key[i]); link[i]=head[bkt]; head[bkt]=i;
        }
        if(direct) vector<U>().swap(key);
        rl=sums(old+L,lo);
        rh=sums(old+L+lo,R-lo);
    }
    U target(const Path& path) const {
        U v=0;
        for(auto s:path) {
            int i=s.start-base;
            for(U c=s.code;c;c/=243,i+=5) v=add2(v,tab[i][c%243],p);
        }
        return sub2(0,v,p);
    }
};
vector<unique_ptr<Stage>> stages;
vector<Path> out;
bool over=false;
void enumerate(size_t depth,Path &path) {
    if(depth==stages.size()) {
        if(out.size()==50000) { over=true; return; }
        out.push_back(path);
        return;
    }
    auto &s=*stages[depth];
    U target=s.target(path);
    s.queries+=s.rh.size()*s.rl.size();
    size_t orig=path.size();
    for(U h=0;h<s.rh.size();h++) {
        U z=sub2(target,s.rh[h],s.p);
        for(U j=0;j<s.rl.size();j++) {
            U need=sub2(z,s.rl[j],s.p);
            for(int i=s.head[s.bucket(need)];i!=-1;i=s.link[i]) {
                if(!s.direct && s.key[i]!=need) continue;
                ++s.hits;
                U r=U(h*s.rl.size()+j);
                if(i) path.push_back({s.old,U(i)});
                if(r) path.push_back({s.old+s.L,r});
                enumerate(depth+1,path);
                path.resize(orig);
                if(over) return;
            }
        }
    }
}
int main() {
    vector<int> primes;
    int x; while(cin>>x) primes.push_back(x);
    int base=0,old=3,lastzero=0;
    vector<Path> paths={Path{},Path{{0,10}},Path{{0,20}}};
    for(size_t at=0;at<primes.size();) {
        vector<Plan> group;
        double parents=paths.size();
        int len=old;
        do {
            int p=primes[at+group.size()],g=n-p+1-len;
            int L=min({14,g,max(0,int(lround((g+log(parents)/log(3.0))/2)))});
            double q=parents*pow(3.,g-L);
            double random_hits=parents*pow(3.,g)/(double(p)*p);
            if(q>800000000. || random_hits>160000000.) {
                cout<<"COST STOP before group starting "<<primes[at]<<" at prime "<<p
                    <<" length "<<len<<" estimated queries "<<q<<" estimated hits "<<random_hits
                    <<" last proven zero length "<<lastzero<<endl;
                return 0;
            }
            group.push_back({p,len,L,q});
            len=n-p+1;
            parents=1+random_hits;
            if(random_hits<0.02) break;
        } while(at+group.size()<primes.size());
        stages.clear();
        for(auto a:group) stages.emplace_back(new Stage(a,base));
        out.clear();
        for(auto &path:paths) { enumerate(0,path); if(over) break; }
        if(over) { cout<<"STORAGE STOP before completing group "<<primes[at]
                        <<" last proven zero length "<<lastzero<<endl; return 0; }
        paths.swap(out);
        old=len;
        if(paths.size()==1 && paths[0].empty()) base=lastzero=old;
        bool loggroup=at==0 || stages.back()->p<4120 || elapsed()>220;
        for(auto &s:stages) loggroup |= s->hits>=500 || s->p>=8171 || s->queries>=2000000;
        if(loggroup) {
            cout<<"(prime:hits/queries)";
            for(auto &s:stages) cout<<" "<<s->p<<":"<<s->hits<<"/"<<s->queries;
            cout<<"  zero-prefix length "<<lastzero<<"  sec "<<int(elapsed())<<endl;
        }
        if(paths.empty()) { cerr<<"ERROR: lost all-zero path"<<endl; return 2; }
        at+=group.size();
        if(elapsed()>210 && at<primes.size()) {
            cout<<"TIME STOP next prime "<<primes[at]<<" last proven zero length "<<lastzero<<endl;
            return 0;
        }
    }
    cout<<"FINAL prefix length "<<old<<" survivors "<<paths.size()<<endl;
    for(const auto &path:paths) {
        cout<<"H";
        for(auto s:path) cout<<" "<<s.start<<":"<<s.code;
        cout<<endl;
    }
}
"""
ps = list(reversed(list(map(int, primerange(4101, 8200)))))
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if cc is None:
    print("No C++ compiler; use a NumPy streaming join instead.")
else:
    with tempfile.TemporaryDirectory() as d:
        source, exe = Path(d)/"pairs.cpp", Path(d)/"pairs"
        source.write_text(src)
        subprocess.run([cc, "-O3", "-std=c++17", str(source), "-o", str(exe)], check=True)
        try:
            run = subprocess.run([str(exe)], input=" ".join(map(str,ps)), text=True,
                                 stdout=subprocess.PIPE, timeout=276, check=True)
            print(run.stdout, end="")
        except subprocess.TimeoutExpired as e:
            print((e.stdout or b"").decode(), "TIMEOUT; unfinished groups do not count.")
```
