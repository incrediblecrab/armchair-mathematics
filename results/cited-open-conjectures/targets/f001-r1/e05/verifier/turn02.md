```python
import os, subprocess, tempfile
from pathlib import Path

wd = Path(tempfile.mkdtemp(prefix="hlverify-", dir=".")).resolve()
print("work directory:", wd, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <climits>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using I = __int128_t;
using L = long long;
template<class T> using Poly = array<T,32>;
constexpr int n=12, W=11, H=22, K=30, M=132;
const int prime[]={1,2,3,5,7,11,13,17,19,23,29,31};
string dec(I x){
    if(x<0) return "-"+dec(-x);
    string s;
    do {s=char('0'+x%10)+s; x/=10;} while(x);
    return s;
}

// Lexicographic ranking for a row of the interlacing array.
struct Rank {
    int ways[n+1][H+1][M+1]{}, off[n][M+1][H+1]{};
    int m;
    Rank(int m):m(m){
        for(int p=0;p<=H;p++) ways[m][p][0]=1;
        for(int i=m-1;i>=0;i--)
            for(int s=0;s<=W*m;s++){
                int cnt=0;
                for(int v=0;v<=H;v++){
                    off[i][s][v]=cnt;
                    if(v>=2*(m-1-i) && v<=2*(n-1-i) && v<=s)
                        cnt+=ways[i+1][v][s-v];
                    ways[i][v][s]=cnt;
                }
            }
    }
    int size() const {return ways[0][H][W*m];}
};

template<class B> struct Layer {
    int d,m;
    Rank oldr,newr;
    const vector<Poly<B>>& old;
    vector<Poly<I>> out;
    vector<Poly<B>> bins;
    int stamp[2049]{}, ids[2049], nb=0, rowid=0;
    int p[n]{}, low[n+1]{}, high[n+1]{};
    Layer(int d,const vector<Poly<B>>& old):d(d),m(d-1),oldr(m),newr(d),
        old(old),out(newr.size()),bins(2049) {
        if(old.size()!=size_t(oldr.size())) throw logic_error("old rank");
    }
    void add(int code,int idx){
        auto &a=bins[code];
        if(stamp[code]!=rowid+1){
            stamp[code]=rowid+1; ids[nb++]=code; a=old[idx];
        } else {
            for(int k=0;k<=K;k++) a[k]+=old[idx][k];
        }
    }

    // Child row v interlaces parent p. A positive block v_i=...=v_{i+b-1}=j
    // contributes 1-(-t)^b precisely if p_i>j>p_{i+b}.
    void branch(int i,int rem,int idx,int pending,int code){
        if(i==m-1){
            const int v=rem;
            int b=(v<p[i]) ? 1 : (pending ? pending+1 : 0);
            add(v>p[i+1] ? code*prime[b] : code,idx);
            return;
        }
        const int lo=max(p[i+1],rem-high[i+1]);
        const int hi=min(p[i],rem-low[i+1]);
        for(int v=lo;v<=hi;v++){
            int b=(v<p[i]) ? 1 : (pending ? pending+1 : 0);
            bool ends=v>p[i+1];
            branch(i+1,rem-v,idx+oldr.off[i][rem][v],
                   ends ? 0 : b,ends ? code*prime[b] : code);
        }
    }
    void calc(){
        // Finite-variable symmetrization is invariant under complement in
        // H^d plus inversion of variables; H-W=W, so reuse the earlier row.
        int rev=0, s=W*d;
        for(int i=0;i<d;i++){
            int v=H-p[d-1-i];
            rev+=newr.off[i][s][v]; s-=v;
        }
        if(rev<rowid){out[rowid]=out[rev];return;}
        for(int i=m-1;i>=0;i--){
            low[i]=low[i+1]+p[i+1]; high[i]=high[i+1]+p[i];
        }
        nb=0;
        branch(0,W*m,0,0,1);
        for(int z=0;z<nb;z++){
            int id=ids[z], f=id;
            Poly<I> a{};
            for(int k=0;k<=K;k++) a[k]=bins[id][k];
            for(int b=1;b<=m && f>1;b++){
                while(f%prime[b]==0){
                    f/=prime[b];
                    if(b%2) for(int k=K;k>=b;k--) a[k]+=a[k-b];
                    else    for(int k=K;k>=b;k--) a[k]-=a[k-b];
                }
            }
            for(int k=0;k<=K;k++) out[rowid][k]+=a[k];
        }
    }
    void enumerate(int i,int prev,int s){
        if(i==d){calc();rowid++;return;}
        for(int v=2*(d-1-i);v<=min({prev,2*(n-1-i),s});v++){
            if(!newr.ways[i+1][v][s-v]) continue;
            p[i]=v; enumerate(i+1,v,s-v);
        }
    }
    vector<Poly<I>> run(){
        enumerate(0,H,W*d);
        if(rowid!=newr.size()) throw logic_error("new rank");
        return move(out);
    }
};
int main(){
    vector<Poly<I>> a(1); a[0][0]=1;
    I mx=1;
    // At most product_i(p_i-p_{i+1}+1) <= 3^11 children (AM-GM,
    // padding to eleven gaps with zeros); each weight has l1 norm <= 2^11.
    const I signedMax=(((I(1)<<126)-1)<<1)+1;
    auto start=chrono::steady_clock::now();
    for(int d=2;d<=n;d++){
        if(mx>signedMax/(177147*I(2048))) throw overflow_error("wide bound");
        if(mx<=LLONG_MAX/177147){
            vector<Poly<L>> small(a.size());
            for(size_t j=0;j<a.size();j++)
                for(int k=0;k<=K;k++) small[j][k]=L(a[j][k]);
            vector<Poly<I>>().swap(a);
            auto layer=make_unique<Layer<L>>(d,small); a=layer->run();
        } else {
            auto layer=make_unique<Layer<I>>(d,a); a=layer->run();
        }
        mx=0;
        for(const auto& v:a) for(I x:v) mx=max(mx,x<0?-x:x);
        cout<<"d="<<d<<" rows="<<a.size()<<" absmax="<<dec(mx)
            <<" sec="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
    for(int k=0;k<=K;k++) cout<<k<<" "<<dec(a.at(0)[k])<<'\n';
}
'''
src = '#include <memory>\n' + src
(wd/"verify.cc").write_text(src)
subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", "verify.cc", "-o", "verify"], cwd=wd, check=True)
subprocess.run(["./verify"], cwd=wd, check=True)
```
