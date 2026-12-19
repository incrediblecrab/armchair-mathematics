```python
from functools import cache
from pathlib import Path
import shutil
import subprocess
import tempfile

@cache
def count(w, n, lo=2):
    if n == 0:
        return int(w == 0)
    return sum(count(w-k, n-1, k) for k in range(lo, w//n+1))

for g in (22, 23):
    w = 3*g-3
    print("Enumeration", g, [(n, count(w, n)) for n in range(1, w//2+1)
                              if (2*g+n-1) % 7 == 0], flush=True)

# Exact integer DVV. For a labelled tuple D, let Z(D) be the sum over
# set partitions of D of the products of connected intersection numbers.
# Store A(D) = 8^(sum(2d+1)/3) prod((2d+1)!!) Z(D). This normalization
# is multiplicative on components. Disconnected DVV has no product term:
# its two split terms together are a single disconnected correlator.
source = r'''
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using B = boost::multiprecision::cpp_int;
using U = uint64_t;
constexpr int M = 67;
using State = array<int,M+1>;
array<U,M+1> p;
array<B,M+1> df;
U choose_[35][35];
unordered_map<U,B> A,C;

U mul(U x,U y) {
    if (x > numeric_limits<U>::max()/y) throw overflow_error("tuple key");
    return x*y;
}
State decode(U k) {
    State s{};
    for(int d=2; k!=1 && d<=M; ++d)
        while(k%p[d]==0) { ++s[d]; k/=p[d]; }
    assert(k==1);
    return s;
}
int degree(const State& s) {
    int t=0;
    for(int d=0;d<=M;++d) t+=s[d]*(2*d+1);
    return t;
}
B disc(State& s,U key,int t) {
    if(s[1]) {
        --s[1];
        B v=disc(s,key,t-3)*(1+8*(t-3));
        ++s[1];
        return v;
    }
    if(s[0]) {
        --s[0];
        B v=0;
        for(int d=2;d<=M;++d) if(int m=s[d]) {
            --s[d]; ++s[d-1];
            v+=8*m*(2*d+1)*disc(s,mul(key/p[d],p[d-1]),t-3);
            ++s[d]; --s[d-1];
        }
        if(int z=s[0]; z>=2) {
            s[0]-=2;
            v+=4*z*(z-1)*disc(s,key,t-3);
            s[0]+=2;
        }
        ++s[0];
        return v;
    }
    auto it=A.find(key);
    if(it!=A.end()) return it->second;
    int d=2;
    while(d<=M && !s[d]) ++d;
    assert(d<=M && t%3==0);
    --s[d];
    U k0=key/p[d];
    B v=0;
    for(int j=d;j<=M;++j) if(int m=s[j]) {
        int h=d+j-1;
        assert(h<=M);
        --s[j]; ++s[h];
        v+=8*m*(2*j+1)*disc(s,mul(k0/p[j],p[h]),t-3);
        ++s[j]; --s[h];
    }
    for(int a=0,b=d-2;a<=b;++a,--b) {
        ++s[a]; ++s[b];
        v+=(a==b?4:8)*disc(s,mul(mul(k0,p[a]),p[b]),t-3);
        --s[a]; --s[b];
    }
    ++s[d];
    A.emplace(key,v);
    return v;
}
B discpos(U key) {
    auto it=A.find(key);
    if(it!=A.end()) return it->second;
    State s=decode(key);
    return disc(s,key,degree(s));
}

struct Group { int d,m; };
B connected(U);
void subtract_splits(const vector<Group>& gs,int i,U whole,U other,
                     int weight,U ways,B& v) {
    if(i==(int)gs.size()) {
        if(other!=1 && weight%3==0)
            v-=connected(whole/other)*discpos(other)*ways;
        return;
    }
    auto [d,m]=gs[i];
    for(int j=0;;++j) {
        subtract_splits(gs,i+1,whole,other,weight,ways*choose_[m][j],v);
        if(j==m) break;
        other=mul(other,p[d]); weight+=d-1;
    }
}
B connected(U key) {
    auto it=C.find(key);
    if(it!=C.end()) return it->second;
    State s=decode(key);
    int t=degree(s);
    assert(key!=1 && t%3==0);
    B v=disc(s,key,t);
    // Distinguish one label. Its connected component has a unique complement.
    int pivot=-1;
    for(int d=2;d<=M;++d)
        if(s[d] && (pivot<0 || s[d]<=s[pivot])) pivot=d;
    --s[pivot];
    vector<Group> gs;
    for(int d=2;d<=M;++d) if(s[d]) gs.push_back({d,s[d]});
    subtract_splits(gs,0,key,1,0,1,v);
    assert(v>0);
    C.emplace(key,v);
    return v;
}
U encode(const vector<int>& ds) {
    U k=1;
    for(int d:ds) k=mul(k,p[d]);
    return k;
}
B scale(const vector<int>& ds) {
    B b=1;
    int t=0;
    for(int d:ds) { t+=2*d+1; b*=df[d]; }
    assert(t%3==0);
    return b<<t; // 8^(t/3)
}
int v7(B x) {
    assert(x>0);
    int v=0;
    while(x%7==0) { ++v; x/=7; }
    return v;
}
void certificate(const char* label,const vector<int>& ds,const B& v) {
    B b=scale(ds), x=v, y=b;
    while(y!=0) { B r=x%y; x=y; y=r; }
    cout<<label<<" d=(";
    for(size_t i=0;i<ds.size();++i) cout<<(i?",":"")<<ds[i];
    cout<<") I="<<v/x<<"/"<<b/x<<" nu7(I)="<<v7(v)-v7(b)<<endl;
}
array<int,M+1> dfval;
array<long long,8> hist;
void enumerate(int w,int n,int lo,U key,int vd,vector<int>& ds) {
    if(n==0) {
        if(w) return;
        B v=connected(key);
        int e=max(0,vd-v7(v));
        if(e>=8) {
            certificate("COUNTEREXAMPLE",ds,v);
            exit(0);
        }
        ++hist[e];
        return;
    }
    for(int k=(n==1?w:lo);k<=w/n;++k) {
        if(k<lo) continue;
        int d=k+1;
        ds.push_back(d);
        enumerate(w-k,n-1,k,mul(key,p[d]),vd+dfval[d],ds);
        ds.pop_back();
    }
}
int main() {
    p[0]=p[1]=1;
    int d=2;
    for(int x=2;d<=M;++x) {
        bool prime=true;
        for(int a=2;a*a<=x;++a) if(x%a==0) { prime=false; break; }
        if(prime) p[d++]=x;
    }
    df[0]=1;
    for(d=1;d<=M;++d) { df[d]=df[d-1]*(2*d+1); dfval[d]=v7(df[d]); }
    for(int i=0;i<35;++i) {
        choose_[i][0]=choose_[i][i]=1;
        for(int j=1;j<i;++j) choose_[i][j]=choose_[i-1][j]+choose_[i-1][j-1];
    }
    A[1]=1;
    B onepointden=1;
    for(int g=1;3*g-2<=M;++g) {
        onepointden*=24*g;
        d=3*g-2;
        if(d>=2) {
            B b=scale({d});
            assert(b%onepointden==0);
            A[p[d]]=b/onepointden;
        }
    }
    vector<int> small={2,2,2}, ref={3,3,3,3,3,3,3,47};
    assert(connected(encode(small))*240==7*scale(small));
    assert(connected(encode(ref))*B("120479517427809172526284573778110568202240000000")
           ==B("4418012802473031180821050067")*scale(ref));
    cout<<"Genus-2 and genus-21 rational cross-checks passed"<<endl;
    for(int g:{22,23}) {
        vector<int> witness=g==22?vector<int>{3,3,3,3,3,8,24,24}
                                 :vector<int>{3,3,3,3,4,4,7,24,24};
        B v=connected(encode(witness));
        assert(v7(scale(witness))-v7(v)==7);
        certificate("Lower-bound witness",witness,v);
        int w=3*g-3;
        for(int n=1;n<=w/2;++n) if((2*g+n-1)%7==0) {
            hist.fill(0);
            vector<int> ds;
            enumerate(w,n,2,1,0,ds);
            long long total=0;
            for(auto h:hist) total+=h;
            cout<<"g="<<g<<" n="<<n<<" checked="<<total<<" hist[0..7]=";
            for(auto h:hist) cout<<" "<<h;
            cout<<" excess=0"<<endl;
        }
    }
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("No C++ compiler; integer DVV needs the Python backend.")
else:
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp) / "dvv")
        build = subprocess.run([compiler, "-std=c++17", "-O2", "-x", "c++",
                                "-", "-o", exe], input=source, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if build.returncode:
            print(build.stdout[:2500])
        else:
            subprocess.run([exe], check=True)
```
