```python
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import which
from subprocess import run

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using P=array<int,8>;
using T=array<P,3>;
using H=array<long long,13>;

int weight(const P& p){int s=0; for(int a:p)s+=a; return s;}
int parity(const P& p){int s=0; for(int a:p)s=2*s+(a&1); return s;}
int cost(const P& p){
    int s=0,b=0,prev=-1;
    for(int a:p){if(a!=prev)b=0; s+=b++; prev=a;}
    return s;
}
void print(const T& t){
    cout<<"(";
    for(auto &p:t){cout<<"(";for(int i=0;i<8;i++)cout<<(i?",":"")<<p[i];cout<<")";}
    cout<<")";
}
struct LR{
    const P &l,&m,&v;
    int cap,ans=0,used[8]{},z[8][8]{},after[8]{};
    struct Bounds{int lo[8],hi[8],prefix[8],slo[9]{},shi[9]{};};
    void row(int i){
        if(i==8){++ans;return;}
        Bounds b;
        int above=0;
        for(int j=0;j<=i;j++){
            b.hi[j]=m[j]-used[j];
            if(j)b.hi[j]=min(b.hi[j],used[j-1]-used[j]);
            b.lo[j]=max(0,m[j]-used[j]-after[i]);
            if(b.lo[j]>b.hi[j])return;
            if(j<i){
                b.prefix[j]=l[i-1]-l[i]+above;
                above+=z[i-1][j];
            }
        }
        for(int j=i;j>=0;j--){
            b.slo[j]=b.slo[j+1]+b.lo[j];
            b.shi[j]=b.shi[j+1]+b.hi[j];
        }
        int r=v[i]-l[i];
        if(b.slo[0]<=r && r<=b.shi[0])fill(i,0,r,r,b);
    }
    void fill(int i,int j,int rem,int r,const Bounds& b){
        int lo=max(b.lo[j],rem-b.shi[j+1]);
        int hi=min(b.hi[j],rem-b.slo[j+1]);
        if(j<i)hi=min(hi,b.prefix[j]-r+rem);
        for(int k=lo;k<=hi;k++){
            used[j]+=k; z[i][j]=k;
            if(j==i)row(i+1); else fill(i,j+1,rem-k,r,b);
            used[j]-=k;
            if(ans>=cap)return;
        }
    }
    int get(){
        int s=0;
        for(int i=7;i>=0;i--){
            after[i]=s;
            if(v[i]<l[i] || v[i]<m[i])return 0;
            s+=v[i]-l[i];
        }
        if(s!=weight(m))return 0;
        int d=0;
        for(int i=0;i<8;i++){
            d+=l[i]+m[i]-v[i]; if(d<0)return 0;
            for(int j=0;j<8;j++){
                if(i+j<8 && v[i+j]>l[i]+m[j])return 0;
                if(i+j>=7 && v[i+j-7]<l[i]+m[j])return 0;
            }
        }
        row(0);return ans;
    }
};
int lr(const T& t,int cap){
    int k=weight(t[0])<weight(t[1]);
    return LR{t[k],t[1-k],t[2],cap}.get();
}
void gen(vector<P>& dest,P &p,int i,int n,int hi){
    if(i==n){dest.push_back(p);return;}
    for(int a=0;a<=hi;a++){p[i]=a;gen(dest,p,i+1,n,a);}
}
T midpoint(const T& a,const T& b){
    T c;
    for(int i=0;i<3;i++)for(int j=0;j<8;j++){
        int s=a[i][j]+b[i][j]; assert(!(s&1));c[i][j]=s/2;
    }
    return c;
}
void showhist(const H& h){
    for(int i=0;i<13;i++)if(h[i])cout<<" "<<i<<":"<<h[i];
}
void example(const T& a,const T& b,const T& c){
    cout<<" W0=";print(a);cout<<" W2=";print(b);cout<<" C=";print(c);
    T twice=c;for(auto &p:twice)for(int &x:p)x*=2;
    cout<<" counts(e0,e2,C,2C; cap 10000)="<<lr(a,10000)<<","<<lr(b,10000)
        <<","<<lr(c,10000)<<","<<lr(twice,10000)<<endl;
}
void search(int w){
    // Full box: l8=m8=0, l1,m1<=w for both endpoints. Weyl forces v1<=2w.
    vector<P> in,out;P p{};gen(in,p,0,7,w);p={};gen(out,p,0,8,2*w);
    map<int,vector<P>> ig;
    for(auto &q:in)ig[parity(q)].push_back(q);
    vector<vector<vector<P>>> vg(16*w+1,vector<vector<P>>(2*w+1));
    for(auto &v:out)vg[weight(v)][v[1]].push_back(v);
    long long four[2]{},pairs=0,buckets=0;
    H hist{},strictcost{};
    T best0{},best2{},bestC{},cost0{},cost2{},costC{};
    int mn=99,mc=99;
    auto start=chrono::steady_clock::now();
    for(auto &lg:ig)for(auto &mg:ig){
        map<int,array<vector<T>,2>> lists;
        for(auto &l:lg.second)for(auto &m:mg.second){
            int s=weight(l)+weight(m);
            for(int k=0;k<2;k++){
                int v2=l[1]+m[0]-2*k;
                if(v2<0)continue;
                for(auto &v:vg[s][v2]){
                    if(v[0]>l[0]+m[0])continue;
                    T t{l,m,v};
                    if(lr(t,5)!=4)continue;
                    lists[parity(v)][k].push_back(t);++four[k];
                }
            }
        }
        for(auto &g:lists){
            auto &ls=g.second;
            if(!ls[0].empty()&&!ls[1].empty())++buckets;
            for(auto &a:ls[0])for(auto &b:ls[1]){
                T c=midpoint(a,b);
                assert(c[0][1]+c[1][0]-c[2][1]==1);
                int f=lr(c,12); ++pairs;++hist[f];
                if(f==3){cout<<"CANDIDATE";example(a,b,c);exit(0);}
                if(f<mn){mn=f;best0=a;best2=b;bestC=c;}
                int x=cost(c[0]),y=cost(c[1]),z=cost(c[2]);
                if(max({x,y,z})<=9 && x+y+z<=13){
                    ++strictcost[f];
                    if(f<mc){mc=f;cost0=a;cost2=b;costC=c;}
                }
            }
        }
    }
    cout<<"width "<<w<<" exactly-four endpoints W0,W2="<<four[0]<<","<<four[1]
        <<" shared parity buckets="<<buckets<<" pairs="<<pairs
        <<" midpoint histogram (12 means >=12):";showhist(hist);
    cout<<" cost-filtered pair histogram:";showhist(strictcost);
    cout<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    if(mn!=99){cout<<"minimum example";example(best0,best2,bestC);}
    if(mc!=99){cout<<"cost-filtered minimum example";example(cost0,cost2,costC);}
}
int main(){
    T a{P{2,2,1,1,0,0,0,0},P{3,2,2,1,1,1,0,0},P{4,3,3,2,1,1,1,1}};
    assert(lr(a,100)==4);
    T c{P{4,2,1,1,0,0,0,0},a[1],P{5,4,3,2,1,1,1,1}};
    assert(lr(c,100)==6);
    search(3);search(4);
}
'''
with TemporaryDirectory(prefix="lr_two_endpoints_") as d:
    p=Path(d)/"mid.cpp"
    p.write_text(src)
    exe=Path(d)/"mid"
    compiler=which("c++") or which("g++") or which("clang++")
    if compiler is None:
        print("No C++ compiler; two-list search not run.")
    else:
        run([compiler,"-std=c++17","-O3",str(p),"-o",str(exe)],check=True)
        run([str(exe)],check=True,timeout=277)
```
