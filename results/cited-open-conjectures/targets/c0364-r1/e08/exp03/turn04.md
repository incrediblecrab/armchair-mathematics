```python
import itertools, math, shutil, subprocess, tempfile
from pathlib import Path

# Reverse the two inputs in each peeled LR coefficient: fix alpha as the
# straight tableau shape. This lets one test UNBOUNDED p > q > r > 0.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using K=array<int,8>;
using Z=long long;
using Clock=chrono::steady_clock;
const auto stop=Clock::now()+chrono::seconds(229);
K mul(K a,int m){for(int &x:a)x*=m;return a;}
void show(K a,int n){cout<<"(";for(int j=0;j<n;j++)cout<<(j?",":"")<<a[j];cout<<")";}

struct LR{
 int n; K a,b,v;
 int u[9][8]{},s[8][8]{};
 Z ans=0,cap;
 void row(int i);
 void fill(int i,int j,int used,const int*l,const int*h,const int*ls,const int*hs){
    if(j>i){row(i+1);return;}
    int rem=v[i]-a[i]-used;
    int L=max(l[j],rem-hs[j+1]),H=min(h[j],rem-ls[j+1]);
    if(i)H=min(H,a[i-1]-a[i]+(j?s[i-1][j-1]:0)-used);
    for(int z=L;z<=H&&ans<cap;z++){
        s[i][j]=used+z;u[i+1][j]=u[i][j]+z;
        fill(i,j+1,used+z,l,h,ls,hs);
    }
 }
};
void LR::row(int i){
 if(i==n){ans++;return;}
 int l[8]{},h[8]{},ls[9]{},hs[9]{};
 for(int j=i;j>=0;j--){
    int k=j+n-1-i;
    l[j]=max(0,(k<n?b[k]:0)-u[i][j]);
    h[j]=b[j]-u[i][j];
    if(j)h[j]=min(h[j],u[i][j-1]-u[i][j]);
    if(l[j]>h[j])return;
    ls[j]=l[j]+ls[j+1];hs[j]=h[j]+hs[j+1];
 }
 int w=v[i]-a[i];if(ls[0]<=w&&w<=hs[0])fill(i,0,0,l,h,ls,hs);
}
Z lr(int n,K a,K b,K v,Z cap=(1LL<<60)){
 LR h{};h.n=n;h.a=a;h.b=b;h.v=v;h.cap=cap;int sum=0;
 for(int i=0;i<n;i++){
    if(a[i]<0||b[i]<0||v[i]<a[i]||v[i]-a[i]>b[0])return 0;
    if(i&&(a[i]>a[i-1]||b[i]>b[i-1]||v[i]>v[i-1]))return 0;
    sum+=v[i]-a[i]-b[i];
 }
 if(!sum)h.row(0);
 return h.ans;
}

struct Stats{Z shapes=0,common=0,qualW=0,cells=0,mx=0,unbounded=0;};
void print(int width,const Stats&s,const char*tag){
 cout<<tag<<" alpha1="<<width<<" shapes="<<s.shapes<<" common_weights="<<s.common
     <<" qualifying_weights="<<s.qualW<<" qualifying_clipped_gap_cells="<<s.cells
     <<" maximal_cells_G1="<<s.mx<<" maxima_with_unbounded_gap="<<s.unbounded<<endl;
}
struct Scan{
 K a{},wt{};int need[3]{},tab[7][16]{},height[16]{},par;
 vector<pair<int,int>> cells;
 unordered_map<uint32_t,vector<uint16_t>> records;
 // A 4-bit field per starting-gap threshold (encoded as gap minus 1).
 void word(int k){
    if(k==(int)cells.size()){
        if(!wt[par])return;
        --wt[par];
        uint32_t key=0;for(int j=0;j<7;j++)key|=uint32_t(wt[j])<<(4*j);
        int rec=(par/2)<<12;
        for(int j=0;j<3;j++)
            rec|=max(0,need[j]+(par==2*j+1)-1)<<(4*j);
        records[key].push_back(rec);
        ++wt[par];return;
    }
    auto [i,j]=cells[k];
    int lo=i?tab[i-1][j]+1:0,hi=min(7-height[j]+i,j+1<a[i]?tab[i][j+1]:6);
    for(int x=lo;x<=hi;x++){
        int gap=x?wt[x]+1-wt[x-1]:0;
        // The three equal pairs have starting gap zero, except the pair
        // containing the removed corner, where the starting gap is one.
        if(x%2&&gap>(x==par))continue;
        int idx=0,old=0;
        if(x&&!(x%2)){
            idx=x/2-1;old=need[idx];need[idx]=max(old,gap);
        }
        tab[i][j]=x;++wt[x];word(k+1);--wt[x];
        if(x&&!(x%2))need[idx]=old;
    }
 }
 bool run(Stats& acc){
    Stats s{};
    for(int i=0;i<7;i++)for(int j=a[i]-1;j>=0;j--){
        cells.emplace_back(i,j);height[j]++;
    }
    for(par=1;par<=5;par+=2)word(0);
    for(auto &kv:records){
        if(Clock::now()>stop)return false;
        int mask=0;for(auto code:kv.second)mask|=1<<(code>>12);
        if(mask!=7)continue;
        ++s.common;
        K w{};for(int j=0;j<7;j++)w[j]=(kv.first>>(4*j))&15;
        // At gap >= w[2*j+2]+1 the following skew row is detached even
        // when the preceding inner row lost a corner. The same holds
        // after any stretch and any allocation of the removed boxes.
        int dim[3],st[3],N=1;
        for(int j=2;j>=0;j--){dim[j]=w[2*j+2]+1;st[j]=N;N*=dim[j];}
        vector<array<unsigned char,3>> val(N);
        for(auto code:kv.second){
            int ix=0;for(int j=0;j<3;j++){
                int t=(code>>(4*j))&15;assert(t<dim[j]);ix+=t*st[j];
            }
            auto &z=val[ix][code>>12];if(z<2)++z;
        }
        for(int j=0;j<3;j++)for(int ix=st[j];ix<N;ix++)if(ix/st[j]%dim[j])
            for(int t=0;t<3;t++)
                val[ix][t]=min(2,val[ix][t]+val[ix-st[j]][t]);
        auto ok=[&](int ix){return val[ix][0]==1&&val[ix][1]==1&&val[ix][2]==1;};
        bool covered=false;
        for(int ix=0;ix<N;ix++)if(ok(ix)){
            ++s.cells;covered=true;
            int d[3];bool maximal=true,ub=false;
            for(int j=0;j<3;j++){
                d[j]=ix/st[j]%dim[j]+1;
                if(d[j]==dim[j])ub=true;
                else if(ok(ix+st[j]))maximal=false;
            }
            if(!maximal)continue;
            int r=d[2],q=r+d[1],p=q+d[0];
            K mu={p,p,q,q,r,r,0,0},g{},mix=mul(mu,3);
            for(int j=0;j<7;j++)g[j]=mu[j]+w[j];
            for(int i:{1,3,5}){
                K b=mu;--b[i];--mix[i];assert(lr(7,b,a,g,2)==1);
            }
            Z G=lr(7,mix,mul(a,3),mul(g,3),2);
            static bool seen=false;
            if(G!=1||(!seen&&min({d[0],d[1],d[2]})>=2&&a[0]>=3)){
                K A=a,V=g;for(int j=0;j<7;j++){A[j]++;V[j]++;}V[7]=1;
                cout<<(G!=1?"EXCEPTION ":"example ")<<"alpha=";show(a,7);
                cout<<" mu=";show(mu,8);cout<<" gamma=";show(g,7);
                cout<<" base=(1,1,1) G="<<lr(7,mix,mul(a,3),mul(g,3))
                    <<" full=";
                for(int m:{1,2,3})cout<<lr(8,mul(A,m),mul(mu,m),mul(V,m))<<",";
                cout<<endl;seen=true;
                if(G!=1)exit(0);
            }
            assert(G==1);++s.mx;s.unbounded+=ub;
        }
        s.qualW+=covered;
    }
    ++acc.shapes;acc.common+=s.common;acc.qualW+=s.qualW;acc.cells+=s.cells;
    acc.mx+=s.mx;acc.unbounded+=s.unbounded;return true;
 }
};
int main(){
 int width=-1; Stats acc{}; K a{};
 while(cin>>a[0]){
    for(int j=1;j<7;j++)cin>>a[j];
    if(a[0]!=width){if(width>=0)print(width,acc,"COMPLETE");width=a[0];acc={};}
    Scan t;t.a=a;
    if(Clock::now()>stop||!t.run(acc)){
        print(width,acc,"PARTIAL (finished shapes only)");
        cout<<"first unfinished alpha=";show(a,7);cout<<endl;return 0;
    }
 }
 if(width>=0)print(width,acc,"COMPLETE");
}
'''
# In width order, test every normalized alpha_7=0, including shapes with
# arbitrarily large equal-part blocks (no Horn-cost or support exclusions).
shapes = sorted(tuple(reversed(t))+(0,) for t in
                itertools.combinations_with_replacement(range(9),6))
data = "".join(" ".join(map(str,a))+"\n" for a in shapes)
with tempfile.TemporaryDirectory(prefix="lr_unbounded_p_") as tmp:
    path=Path(tmp)
    (path/"scan.cpp").write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17",
                    str(path/"scan.cpp"),"-o",str(path/"scan")],check=True)
    subprocess.run([str(path/"scan")],input=data,text=True,check=True)
```
