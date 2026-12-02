```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Separate the requested profile inequality itself from the inherited local
# capacity and mixed-pair cuts used in turn 2. Enumerate profiles first.
# If s+t-1 >= m, both incident budgets are >= m, since d_i >= k+s-1
# and t <= k. Thus the discount is always #{d_l>=m}-2, independent of
# which pair attained the maximum. Equal profiles take unordered budgets.
cpp = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using A=array<unsigned char,16>;
struct Shape { A h{}; int len,n,source; };
struct Budget { int E,ge[16]{}; bool seen=false; };
struct Type {
    vector<pair<int,U>> counts;
    unordered_map<U,U> memo;
};
int k,r,N,freeD,K[37][37],nD;
U basis[9][13],answer,leaf;
map<array<int,12>,int> rankD;
vector<Budget> budgets;
unordered_map<U,Type> types;
vector<Shape> opt[37];

void budgetgen(int j,int lo,int room,array<int,12>& ds){
    if(j==r){
        Budget b;b.E=room;
        for(int i=0;i<r;i++)for(int m=1;m<2*k;m++)b.ge[m]+=(ds[i]>=m);
        rankD.emplace(ds,budgets.size());budgets.push_back(b);return;
    }
    for(int d=lo;d<=room/(r-j);d++){ds[j]=d;budgetgen(j+1,d,room-d,ds);}
}
void optgen(Shape h,int last){
    if(h.n && h.source+h.len-1<=freeD)opt[h.n].push_back(h);
    if(h.len==k)return;
    for(int x=1;x<=min(last,N-r+1-h.n);x++){
        Shape b=h;b.h[b.len++]=x;b.n+=x;b.source+=max(0,x-r+2);
        if(b.source+b.len-1<=freeD)optgen(b,x);
    }
}
void allocations(int i,int extra,array<int,12>& ds,const array<int,12>& mins,
                 const array<bool,12>& same,vector<U>& cnt){
    if(i==r){
        auto x=ds;sort(x.begin(),x.begin()+r);
        cnt[rankD.at(x)]++;return;
    }
    int lo=same[i]?ds[i-1]:mins[i];
    for(int d=lo;d<=mins[i]+extra;d++){
        ds[i]=d;allocations(i+1,extra-(d-mins[i]),ds,mins,same,cnt);
    }
}
Type newtype(U code){
    array<int,12> ds{},mins{};array<bool,12> same{};int ix=0,extra=freeD;
    for(int l=1;l<=k;l++)for(int rep=1;rep<=r;rep++){
        int count=(code/basis[l][rep])%(1+r/rep);
        for(int g=0;g<count;g++)for(int j=0;j<rep;j++){
            if(ix>=r)abort();
            mins[ix]=k+l-1;same[ix++]=(j>0);extra-=l-1;
        }
    }
    if(ix!=r||extra<0)abort();
    vector<U> cnt(budgets.size());allocations(0,extra,ds,mins,same,cnt);
    Type t;
    for(int i=0;i<int(cnt.size());i++)if(cnt[i])t.counts.emplace_back(i,cnt[i]);
    return t;
}
U countD(U code,const A&R,int low){
    U sig=low;
    for(int m=k;m<2*k-1;m++)sig=(sig<<6)|R[m];
    auto[it,added]=types.try_emplace(code);
    if(added)it->second=newtype(code);
    Type&t=it->second;
    auto[q,fresh]=t.memo.try_emplace(sig,0);
    if(fresh){
        for(auto[id,mul]:t.counts){
            Budget&b=budgets[id];
            if(b.E<low)continue;
            int x=low;
            for(int m=k;m<2*k-1 && R[m];m++)
                x+=max(0,int(R[m])+2-b.ge[m+1]);
            if(x<=b.E){q->second+=mul;b.seen=true;}
        }
    }
    return q->second;
}
void dfs(int left,int remaining,int prevN,int prevIndex,int rep,
         U type,int extra,int maxlen,const A& peak,const A& curve){
    int lo=left==1?remaining:max(1,prevN);
    for(int n=lo;n<=remaining/left && n<=N-r+1;n++){
        const auto& v=opt[n];
        for(int j=(n==prevN?prevIndex:0);j<int(v.size());j++){
            const Shape&h=v[j];
            int room=extra-h.len+1;
            if(room<0)break;
            if(h.source>room)continue;
            A z=curve;
            for(int s=0;s<maxlen;s++)for(int t=0;t<h.len;t++)
                z[s+t]=max<int>(z[s+t],K[peak[s]][h.h[t]]);
            int L=max(maxlen,h.len);
            for(int m=maxlen+h.len-3;m>=0;m--)z[m]=max(z[m],z[m+1]);
            int low=0;
            for(int m=0;m<k && z[m]>r-2;m++)low+=z[m]+2-r;
            int lb=low;
            for(int m=k;m<2*L-1 && z[m]>r-2;m++)lb+=z[m]+2-r;
            if(lb>room)continue;
            bool dup=n==prevN && j==prevIndex;
            U next=dup?type-basis[h.len][rep]+basis[h.len][rep+1]:type+basis[h.len][1];
            if(left==1){answer+=countD(next,z,low);leaf++;continue;}
            A a=peak;for(int s=0;s<h.len;s++)a[s]=max(a[s],h.h[s]);
            dfs(left-1,remaining-n,n,j,dup?rep+1:1,next,room,L,a,z);
        }
    }
}
int main(int argc,char**argv){
    for(int x=1;x<=36;x++)for(int y=1;y<=36;y++){
        K[x][y]=36;for(int q=1;q<=36;q++)if(36%q==0)
            K[x][y]=min(K[x][y],q*((x+q-1)/q+(y+q-1)/q-1));
    }
    for(k=argc>1?atoi(argv[1]):8;k>=(argc>2?atoi(argv[2]):3);k--)for(r=3;r<=36/k;r++){
        auto start=chrono::steady_clock::now();
        N=37-k;freeD=36-r*k;
        U b=1;
        for(int l=1;l<=k;l++)for(int g=1;g<=r;g++){
            basis[l][g]=b;if(b>~U(0)/(1+r/g))abort();b*=1+r/g;
        }
        array<int,12> ds{};
        rankD.clear();budgets.clear();types.clear();answer=leaf=0;
        budgetgen(0,k,36,ds);
        for(auto&v:opt)v.clear();
        optgen(Shape{},N);
        for(auto&v:opt)sort(v.begin(),v.end(),[](auto&a,auto&b){
            return a.len!=b.len?a.len<b.len:a.h<b.h;
        });
        dfs(r,N,0,-1,0,0,freeD,0,A{},A{});
        cout<<k<<" "<<r<<" | "<<count_if(budgets.begin(),budgets.end(),[](const auto&b){return b.seen;})
            <<" "<<answer<<" | "<<leaf<<" "<<types.size()<<" | "
            <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
}
'''
with TemporaryDirectory() as w:
    src=Path(w)/"pure.cpp"; exe=Path(w)/"pure"
    src.write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
    print("k r | standalone surviving budgets, canonical (budget,profile) multisets | candidate profile multisets, types | seconds",flush=True)
    try:
        p=subprocess.run([str(exe)],capture_output=True,timeout=265,check=True)
        print(p.stdout.decode(),end="")
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b'').decode(),end="")
        print("PARTIAL")
```
