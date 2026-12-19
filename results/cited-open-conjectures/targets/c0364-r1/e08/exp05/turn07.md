```python
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import which
from subprocess import run

# Dual screen for the two-list search: a midpoint of two endpoints
# with >=4 tableaux each has >=7 tableaux at 2C. Thus checking 2C
# for each three-tableau midpoint excludes *all* its endpoint splits,
# not just splits with small endpoints or with exactly four tableaux.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using P=array<int,8>;
using T=array<P,3>;
using Clock=chrono::steady_clock;
const auto start=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-start).count();}
int wt(const P&p){int s=0;for(int x:p)s+=x;return s;}
int cost(const P&p){int s=0,b=0,last=-1;for(int x:p){if(x!=last)b=0;s+=b++;last=x;}return s;}
void pt(const T&t){
    cout<<"(";
    for(const P&p:t){cout<<"(";for(int i=0;i<8;i++)cout<<(i?",":"")<<p[i];cout<<")";}
    cout<<")";
}
T dbl(T t){for(auto&p:t)for(int&x:p)x*=2;return t;}

struct Counter{
    const P &l,&m,&v;
    int cap;
    bool emit;
    int ans=0,h=8,u[8]{},z[8][8]{},future[8]{};
    struct Bounds{int lo[8],hi[8],lower[8],upper[8],sl[9]{},sh[9]{};};
    void row(int i){
        if(i==8){
            ++ans;
            if(emit){
                for(int r=0;r<8;r++){
                    if(r)cout<<"/";
                    for(int j=r;j>=0;j--)for(int k=0;k<z[r][j];k++)cout<<j+1;
                }
                cout<<endl;
            }
            return;
        }
        Bounds b;
        int a=0, r=v[i]-l[i];
        for(int j=0;j<=i;j++){
            b.hi[j]=m[j]-u[j];
            if(j)b.hi[j]=min(b.hi[j],u[j-1]-u[j]);
            // Each letter occurs at most once in each remaining column.
            b.lo[j]=max(0,m[j]-u[j]-future[i]);
            // Interlacing the used contents through all remaining rows.
            if(j+7-i<8)b.lo[j]=max(b.lo[j],m[j+7-i]-u[j]);
            if(b.hi[j]<b.lo[j])return;
            b.upper[j]=(j==i?r:l[i-1]-l[i]+a);
            if(j<i)a+=z[i-1][j];
            // Cells with d cells underneath must have letter <=h-d.
            int d=max(0,h-1-j);
            b.lower[j]=(i+d<8?max(0,v[i+d]-l[i]):0);
            if(b.lower[j]>b.upper[j])return;
        }
        for(int j=i;j>=0;j--){b.sl[j]=b.sl[j+1]+b.lo[j];b.sh[j]=b.sh[j+1]+b.hi[j];}
        if(b.sl[0]<=r && r<=b.sh[0])fill(i,0,r,r,b);
    }
    void fill(int i,int j,int rem,int r,const Bounds&b){
        int lo=max({b.lo[j],rem-b.sh[j+1],b.lower[j]-r+rem});
        int hi=min({b.hi[j],rem-b.sl[j+1],b.upper[j]-r+rem});
        for(int k=lo;k<=hi;k++){
            z[i][j]=k;u[j]+=k;
            if(j==i)row(i+1);else fill(i,j+1,rem-k,r,b);
            u[j]-=k;if(ans>=cap)return;
        }
    }
    int get(){
        int unioncols=0,delta=0;
        for(int i=7;i>=0;i--){
            if(v[i]<m[i]||v[i]<l[i])return 0;
            future[i]=unioncols;
            unioncols+=v[i]-max(l[i],i<7?v[i+1]:0);
        }
        for(int i=0;i<8;i++){
            delta+=l[i]+m[i]-v[i];if(delta<0)return 0;
            for(int j=0;j<8;j++){
                if(i+j<8 && v[i+j]>l[i]+m[j])return 0;
                if(i+j>=7 && v[i+j-7]<l[i]+m[j])return 0;
            }
        }
        if(delta)return 0;
        while(h && !m[h-1])--h;
        row(0);return ans;
    }
};
int lr(const T&t,int cap,bool emit=false){
    int k=!emit && wt(t[0])<wt(t[1]);
    return Counter{t[k],t[1-k],t[2],cap,emit}.get();
}
void gen(vector<P>&v,P&p,int i,int n,int hi){
    if(i==n){v.push_back(p);return;}
    for(int x=0;x<=hi;x++){p[i]=x;gen(v,p,i+1,n,x);}
}

// Independent verifier: enumerate arbitrary row-reading words by cells,
// with only the LR rule, for a reproducible subset of the search.
int words(const T&t,int cap){
    auto &l=t[0],&m=t[1],&v=t[2];
    int at[8][20],top[160],right[160],k=0,word[160],used[8]{},ans=0;
    for(auto &r:at)fill(r,r+20,-1);
    for(int i=0;i<8;i++){
        if(l[i]>v[i])return 0;
        assert(v[i]<20);
        for(int j=v[i];j>l[i];--j){
            top[k]=i?at[i-1][j]:-1;
            right[k]=j==v[i]?-1:at[i][j+1];
            at[i][j]=k++;
        }
    }
    if(k!=wt(m))return 0;
    auto rec=[&](auto&&self,int s)->void{
        if(s==k){++ans;return;}
        int lo=top[s]<0?0:1+word[top[s]],hi=right[s]<0?7:word[right[s]];
        for(int j=lo;j<=hi;j++){
            if(used[j]>=m[j] || (j && used[j]>=used[j-1]))continue;
            word[s]=j;++used[j];self(self,s+1);--used[j];
            if(ans==cap)return;
        }
    };
    rec(rec,0);return ans;
}

struct Stats{
    long long t=0,three=0,five=0,six=0,cfive=0,csix=0,checks=0;
    void print(){
        cout<<" trace/W candidates="<<t<<" base3="<<three<<" F2=5:"<<five
            <<" F2=6:"<<six<<" wall-cost subset F2=5:"<<cfive<<" F2=6:"<<csix
            <<" independent cell checks="<<checks<<" seconds="<<sec()<<endl;
    }
};
bool search(int w,int narrow){
    vector<P> in,out;P p{};
    gen(in,p,0,7,w);p={};gen(out,p,0,8,2*w);
    vector<vector<vector<P>>> vg(16*w+1,vector<vector<P>>(2*w+1));
    for(auto &v:out)vg[wt(v)][v[1]].push_back(v);
    Stats a;
    int ldone=0;
    for(auto &l:in){
        if(sec()>254){
            cout<<"PARTIAL width="<<w<<" smaller-input-width<="<<narrow
                <<" completed lambda prefixes="<<ldone<<"/"<<in.size();
            a.print();return false;
        }
        for(auto &m:in){
            if(max(l[0],m[0])!=w || min(l[0],m[0])>narrow)continue;
            int v2=l[1]+m[0]-1;
            if(v2<0)continue;
            for(auto &v:vg[wt(l)+wt(m)][v2]){
                ++a.t;
                T c{l,m,v};int f=lr(c,4);
                if(w<=4 && a.t%8191==1){
                    assert(f==words(c,4));++a.checks;
                }
                if(f!=3)continue;
                ++a.three;
                T two=dbl(c);int g=lr(two,7);
                if(w<=4 && a.three%16381==1){
                    assert(g==words(two,7));++a.checks;
                }
                if(g>=7){
                    cout<<"COUNTEREXAMPLE C=";pt(c);cout<<" base words:"<<endl;
                    assert(lr(c,8,true)==3);cout<<"seven words at 2C:"<<endl;
                    assert(lr(two,7,true)==7);return false;
                }
                if(g!=5 && g!=6){
                    cout<<"OFF-LAW C=";pt(c);cout<<" F1=3 F2="<<g<<endl;return false;
                }
                bool filtered=max({cost(l),cost(m),cost(v)})<=9 && cost(l)+cost(m)+cost(v)<=13;
                if(g==5){++a.five;a.cfive+=filtered;}else{++a.six;a.csix+=filtered;}
            }
        }
        ++ldone;
    }
    cout<<"COMPLETE max-input-width="<<w<<" smaller-input-width<="<<narrow;
    a.print();return true;
}
int main(){
    T a{P{2,2,1,1,0,0,0,0},P{3,2,2,1,1,1,0,0},P{4,3,3,2,1,1,1,1}};
    assert(lr(a,10)==4 && words(a,10)==4);
    T c{P{4,4,4,4,2,2,1,0},P{3,2,2,2,1,1,0,0},P{7,6,5,5,3,3,2,1}};
    assert(lr(c,15)==4 && lr(dbl(c),15)==10 && words(dbl(c),15)==10);
    for(int w=1;w<=5;w++)if(!search(w,w))return 0;
    if(sec()<190)search(6,3);
}
'''
with TemporaryDirectory(prefix="lr_midpoint_dual_") as d:
    p=Path(d)/"screen.cpp"
    p.write_text(src)
    exe=Path(d)/"screen"
    cc=which("c++") or which("g++") or which("clang++")
    if cc is None:
        print("No compiler; no dual screen performed.")
    else:
        run([cc,"-std=c++17","-O3",str(p),"-o",str(exe)],check=True)
        run([str(exe)],check=True,timeout=283)
```
