```python
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;
using I=int64_t;
constexpr int N=29;
constexpr U F=(1u<<N)-1;
int pc(U x){return __builtin_popcount(x);}
U rot(U x,int t){return ((x<<t)&F)|(x>>(N-t));}
I C[30][30];
int a[29],pw[28];
array<vector<pair<U,int>>,30> jobs;
void necklaces(int t,int p,U D,int sum){
    if(t==29){
        if(28%p==0 && sum%29==0){
            int d=pc(D);
            jobs[d].emplace_back(D,p);
            jobs[d+1].emplace_back(D|1u,p);
        }
        return;
    }
    int x=pw[t-1],j=a[t-p];
    a[t]=j;
    necklaces(t+1,p,D|(U(j)<<x),sum+j*x);
    if(!j){a[t]=1;necklaces(t+1,t,D|(1u<<x),sum+x);}
}

// For a two-shift anchor {a,b} let J=(D+a) intersect (D+b).
// Its witness mask is exactly {a,b}, since J contains the anchor hole.
// Pair every a-only hole X union E (X subset J, E nonempty outside J)
// with (J\X) union phi(E), using a bijection of the exclusive coordinates
// of the cubes. Their union contains J but fits neither cube. This perfect
// conflict matching bounds the entire two-shift cut by 2^d. Hence only
// smallest mask sizes k>=3 need any further search.
unordered_map<uint64_t,U> memo[30];
U rank_risk(int d,const array<int,15>& h){
    uint64_t key=0;
    for(int j=1;j<=14;++j) key=(key<<4)|(h[j]/2);
    auto it=memo[d].find(key);
    if(it!=memo[d].end()) return it->second;
    I incid[30]={},lim=I(1)<<d;
    for(int j=1;j<=14;++j) if(h[j])
        for(int r=0;r<=d-j;++r) incid[r]+=h[j]*C[d-j][r];
    U risk=0;
    for(int k=3;k<=d;++k){
        I bound=0;
        for(int r=0;r<=d;++r){
            I u=min(C[d][r],incid[r]/(k-1));
            bound+=min(k*u,N*u/k);
        }
        if(bound>lim) risk|=1u<<k;
    }
    return memo[d][key]=risk;
}

vector<pair<U,I>> half(const vector<U>& p,int b,int e){
    vector<U> m(1u<<(e-b),F);
    for(int j=b;j<e;++j){
        unsigned z=1u<<(j-b);
        for(unsigned i=0;i<z;++i)m[i+z]=m[i]&p[j];
    }
    sort(m.begin(),m.end());
    vector<pair<U,I>> v;
    for(U x:m){
        if(v.empty()||x!=v.back().first)v.emplace_back(x,1);
        else ++v.back().second;
    }
    return v;
}
array<I,30> hist(U D,int d){
    vector<U> p;
    for(U rem=D;rem;rem&=rem-1){
        U b=rem&-rem,w=0;
        for(int t=0;t<N;++t) if(rot(D,t)&b)w|=1u<<t;
        p.push_back(w);
    }
    auto L=half(p,0,d/2),R=half(p,d/2,d);
    vector<U> m;
    vector<I> c;
    bool unit=true;
    for(auto [x,w]:R){m.push_back(x);c.push_back(w);unit&=(w==1);}
    array<I,30> h{};
    for(auto [x,w]:L){
        array<I,30> row{};
        if(unit){for(U y:m)++row[pc(x&y)];}
        else{for(size_t i=0;i<m.size();++i)row[pc(x&m[i])]+=c[i];}
        for(int s=1;s<=N;++s)h[s]+=w*row[s];
    }
    I sum=0;
    for(int s=1;s<=N;++s){sum+=h[s];assert(N*h[s]%s==0);}
    assert(sum==(I(1)<<d) && h[N]==1);
    return h;
}
int main(){
    C[0][0]=1;
    for(int n=1;n<=N;++n){
        C[n][0]=1;
        for(int r=1;r<=n;++r) C[n][r]=C[n-1][r-1]+C[n-1][r];
    }
    int x=1;for(int &v:pw){v=x;x=2*x%N;}
    assert(x==1 && pw[14]==28);
    necklaces(1,1,0,0);
    auto start=chrono::steady_clock::now();
    for(int d=10;d<N;++d){
        I n=0,label=0,quick=0,rank=0,exact=0,hardlabel=0;
        array<int,30> byk{};
        vector<pair<U,U>> hard;
        bool done=true;
        for(auto [D,p]:jobs[d]){
            if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>240){
                done=false;break;
            }
            ++n;label+=N*p;
            I lim=I(1)<<d,incid=0;
            array<int,15> diff{};
            for(int t=1;t<=14;++t){
                int s=pc(D&rot(D,t));
                diff[d-s]+=2;incid+=I(2)<<s;
            }
            if(3*incid<=2*lim){++quick;continue;}
            U risk=rank_risk(d,diff);
            if(!risk){++rank;continue;}
            auto h=hist(D,d);
            for(int k=3;k<=d;++k) if(risk>>k&1u){
                I bound=0;
                for(int s=k;s<=N;++s)bound+=min(k*h[s],N*h[s]/s);
                if(!h[k]||bound<=lim)risk^=1u<<k;
            }
            if(!risk){++exact;continue;}
            hard.emplace_back(D,risk);hardlabel+=N*p;
            for(int k=3;k<=d;++k)if(risk>>k&1u)++byk[k];
        }
        if(done) assert(label==C[N][d]);
        assert(n==quick+rank+exact+I(hard.size()));
        cout<<(done?"COMPLETE_SCREEN":"PARTIAL_SCREEN")<<" d="<<d
            <<" classes="<<n<<" labeled="<<label<<" quick/rank/hist="
            <<quick<<"/"<<rank<<"/"<<exact<<" unresolved="<<hard.size()
            <<" unresolved_labeled="<<hardlabel<<" k:classes";
        for(int k=3;k<=d;++k)if(byk[k])cout<<" "<<k<<":"<<byk[k];
        cout<<" D:risk_bits";
        size_t show=hard.size()<=40?hard.size():5;
        for(size_t i=0;i<show;++i)cout<<" "<<hard[i].first<<":"<<hard[i].second;
        cout<<endl;
        if(!done)break;
    }
}
"""
with tempfile.TemporaryDirectory(prefix="cuts29_") as tmp:
    path = Path(tmp)
    (path / "main.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
    subprocess.run([cc, "-O3", "-march=native", "-std=c++17", "main.cpp", "-o", "main"],
                   cwd=path, check=True, timeout=30)
    subprocess.run([str(path / "main")], cwd=path, check=True, timeout=260)
```
