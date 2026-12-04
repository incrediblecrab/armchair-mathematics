```python
from pathlib import Path
import math
import shutil
import subprocess
import tempfile

work = Path(tempfile.mkdtemp(prefix="z29cuts_"))
print("workspace", work, flush=True)
header = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <functional>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint32_t;
using I = int64_t;
constexpr int N=29;
constexpr U F=(1u<<N)-1;
int pc(U x){return __builtin_popcount(x);}
U rot(U x,int t){return ((x<<t)&F)|(x>>(N-t));}
I C[30][30];
void init(){
    C[0][0]=1;
    for(int n=1;n<=29;++n){
        C[n][0]=1;
        for(int r=1;r<=n;++r) C[n][r]=C[n-1][r-1]+C[n-1][r];
    }
}
// The unique translate with coordinate sum zero is preserved by dilation.
// In the order 1,2,4,... of the nonzero residues, dilation is rotation.
int a[30],powers[28];
void necklaces(int t,int p,U D,int sum,const function<void(U,int)>& visit){
    if(t==29){
        if(28%p==0 && sum%29==0){
            visit(D,p);
            visit(D|1u,p);
        }
        return;
    }
    int x=powers[t-1], j=a[t-p];
    a[t]=j;
    necklaces(t+1,p,D|(U(j)<<x),sum+j*x,visit);
    if(!j){
        a[t]=1;
        necklaces(t+1,t,D|(1u<<x),sum+x,visit);
    }
}
void reps(const function<void(U,int)>& visit){
    int x=1;
    for(auto &v:powers){v=x;x=2*x%29;}
    assert(x==1 && powers[14]==28);
    necklaces(1,1,0,0,visit);
}
"""
main = r"""
unordered_map<uint64_t,bool> cache[30];
struct Stats{
    I classes=0,labeled=0,quick=0,rank=0,hist=0,hard=0,skipped=0;
    I hard_labeled=0,work=0;
    vector<U> examples;
} st[30];

// h[j] counts nonzero shifts t with |D \ (D+t)| = j.
bool rank_screen(int d,const array<int,15>& h){
    uint64_t key=0;
    for(int j=1;j<=14;++j) key=(key<<4)|(h[j]/2);
    auto it=cache[d].find(key);
    if(it!=cache[d].end()) return it->second;
    I lim=I(1)<<d, incidence[30]={};
    for(int j=1;j<=14;++j) if(h[j])
        for(int r=0;r<=d-j;++r)
            incidence[r]+=h[j]*C[d-j][r];
    bool good=true;
    for(int k=2;k<=d && good;++k){
        I bound=0;
        for(int r=0;r<=d;++r){
            // A rank-r hole in D with at least k witnesses contributes
            // at least k-1 incidences with the other translates.
            I u=min(C[d][r],incidence[r]/(k-1));
            bound+=min(k*u,N*u/k);
        }
        if(bound>lim) good=false;
    }
    return cache[d][key]=good;
}
bool hist_screen(U D,int d){
    vector<uint8_t> mult(1u<<d,1);
    for(int t=1;t<N;++t){
        U V=D&rot(D,t), compressed=0, rem=D;
        for(int i=0;rem;++i){
            U bit=rem&-rem;
            if(bit&V) compressed|=1u<<i;
            rem^=bit;
        }
        U h=compressed;
        for(;;){
            ++mult[h];
            if(!h) break;
            h=(h-1)&compressed;
        }
    }
    I freq[30]={};
    for(auto s:mult) ++freq[s];
    I global[30]={};
    for(int s=2;s<=N;++s){
        assert(N*freq[s]%s==0);
        global[s]=N*freq[s]/s;
    }
    for(int k=2;k<=N;++k) if(freq[k]){
        I bound=0;
        for(int s=k;s<=N;++s) bound+=min(k*freq[s],global[s]);
        if(bound>(I(1)<<d)) return false;
    }
    return true;
}
int main(){
    init();
    ofstream out("remaining.tsv");
    reps([&](U D,int p){
        int d=pc(D);
        if(d<2 || d>=N) return;
        auto &s=st[d];
        ++s.classes;s.labeled+=N*p;
        I lim=I(1)<<d, incid=0;
        array<int,15> h{};
        for(int t=1;t<=14;++t){
            int m=pc(D&rot(D,t));
            h[d-m]+=2; incid+=I(2)<<m;
        }
        // For minimum mask size k >= 2 the anchor gives at most
        // k*incid/(k-1) <= 2*incid holes. A singleton is canonical.
        if(2*incid<=lim){++s.quick;return;}
        if(rank_screen(d,h)){++s.rank;return;}
        bool evaluated=d<=20 && s.work+lim+incid<=400000000;
        if(evaluated){
            s.work+=lim+incid;
            if(hist_screen(D,d)){++s.hist;return;}
        }else ++s.skipped;
        ++s.hard;s.hard_labeled+=N*p;
        out<<d<<' '<<D<<' '<<N*p<<' '<<evaluated<<'\n';
        if(s.examples.size()<3) s.examples.push_back(D);
    });
    for(int d=2;d<N;++d){
        auto &s=st[d];assert(s.labeled==C[N][d]);
        assert(s.quick+s.rank+s.hist+s.hard==s.classes);
        cout<<d<<" "<<s.classes<<" "<<s.labeled<<" "<<s.quick<<" "<<s.rank
            <<" "<<s.hist<<" "<<s.hard<<" "<<s.hard_labeled<<" "<<s.skipped;
        for(U D:s.examples)cout<<" "<<D;
        cout<<"\n";
    }
    assert(out.good());
}
"""
(work / "base.hpp").write_text(header)
(work / "screen.cpp").write_text('#include "base.hpp"\n' + main)
compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
assert compiler, "no C++ compiler for the affine census"
subprocess.run([compiler, "-O3", "-std=c++17", "screen.cpp", "-o", "screen"],
               cwd=work, check=True, timeout=40)
print("d classes labeled quick rank hist remaining remaining_labeled hist_skipped first_remaining_D_masks", flush=True)
subprocess.run([str(work / "screen")], cwd=work, check=True, timeout=245)
```
