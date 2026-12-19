```python
import itertools, shutil, subprocess, tempfile
from pathlib import Path

# Fix alpha instead of beta. Test all beta, gamma with exactly three
# structurally possible top-row allocations (some parents may still be zero).
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using K=array<int,8>; using Z=long long;
using Clock=chrono::steady_clock;
const auto stop=Clock::now()+chrono::seconds(229);
K mul(K a,int m){for(int& x:a)x*=m;return a;}
void show(K a,int n){cout<<"(";for(int i=0;i<n;i++)cout<<(i?",":"")<<a[i];cout<<")";}
struct LR{
 int n;K a,b,v;int u[9][8]{},p[8][8]{};Z ans=0;
 void row(int i);
 void fill(int i,int j,int s,const int*l,const int*h,const int*ls,const int*hs){
    if(j>i){row(i+1);return;}
    int rem=v[i]-a[i]-s,L=max(l[j],rem-hs[j+1]),H=min(h[j],rem-ls[j+1]);
    if(i)H=min(H,a[i-1]-a[i]+(j?p[i-1][j-1]:0)-s);
    for(int z=L;z<=H;z++){
        u[i+1][j]=u[i][j]+z;p[i][j]=s+z;
        fill(i,j+1,s+z,l,h,ls,hs);
    }
 }
};
void LR::row(int i){
 if(i==n){++ans;return;}
 int l[8]{},h[8]{},ls[9]{},hs[9]{};
 for(int j=i;j>=0;j--){
    int k=j+n-1-i;l[j]=max(0,(k<n?b[k]:0)-u[i][j]);
    h[j]=b[j]-u[i][j];if(j)h[j]=min(h[j],u[i][j-1]-u[i][j]);
    if(l[j]>h[j])return;
    ls[j]=l[j]+ls[j+1];hs[j]=h[j]+hs[j+1];
 }
 int w=v[i]-a[i];if(ls[0]<=w&&w<=hs[0])fill(i,0,0,l,h,ls,hs);
}
Z lr(int n,K a,K b,K v){
 LR z{};z.n=n;z.a=a;z.b=b;z.v=v;int bal=0;
 for(int i=0;i<n;i++){
    if(a[i]<0||b[i]<0||v[i]<a[i]||v[i]-a[i]>b[0])return 0;
    if(i&&(a[i]>a[i-1]||b[i]>b[i-1]||v[i]>v[i-1]))return 0;
    bal+=v[i]-a[i]-b[i];
 }
 if(!bal)z.row(0);return z.ans;
}

struct Stats{
 Z shapes=0,weights=0,cells[4]{},maxima[4]{},F5=0,F6=0,H2=0,G1=0,zmix=0;
 void print(int width,const char* tag){
    cout<<tag<<" width="<<width<<" alphas="<<shapes<<" weights="<<weights;
    cout<<" base3_cells_by_1_2_3_positive="<<cells[1]<<","<<cells[2]<<","<<cells[3];
    cout<<" maximal_by_1_2_3_positive="<<maxima[1]<<","<<maxima[2]<<","<<maxima[3];
    cout<<" F2=5:"<<F5<<" F2=6:"<<F6<<" H=2:"<<H2<<" G=1:"<<G1
        <<" mixed_zero_parent_tested_all_zero="<<zmix<<endl;
 }
};
struct Scan{
 K a{},shape{},wt{},need{};int E[3]{},firstgap,par;
 vector<pair<int,int>> cells;int tab[7][10]{},height[10]{};
 unordered_map<uint32_t,vector<uint32_t>> rec;
 void word(int k){
    if(k==(int)cells.size()){
        uint32_t w=0,t=uint32_t(par)<<24;
        for(int j=0;j<7;j++)w|=uint32_t(wt[j])<<(4*j);
        for(int j=0;j<6;j++)t|=uint32_t(need[j])<<(4*j);
        rec[w].push_back(t);return;
    }
    auto [i,j]=cells[k];
    int lo=i?tab[i-1][j]+1:0,hi=min(7-height[j]+i,j+1<shape[i]?tab[i][j+1]:6);
    for(int x=lo;x<=hi;x++){
        tab[i][j]=x;++wt[x];int old=0;
        if(x){old=need[x-1];need[x-1]=max(old,wt[x]-wt[x-1]);}
        word(k+1);
        if(x)need[x-1]=old;
        --wt[x];
    }
 }
 bool run(Stats& S){
    vector<int> corners;
    for(int i=1;i<7;i++)if(a[i]<a[i-1])corners.push_back(i);
    firstgap=corners.size()==2;
    if(firstgap)corners.insert(corners.begin(),0);
    assert(corners.size()==3);copy(corners.begin(),corners.end(),E);
    for(par=0;par<3;par++){
        shape=a;++shape[E[par]];cells.clear();fill(height,height+10,0);
        for(int i=0;i<7;i++)for(int j=shape[i]-1;j>=0;j--){cells.emplace_back(i,j);++height[j];}
        word(0);
    }
    for(auto &kv:rec){
        if(Clock::now()>stop)return false;
        ++S.weights;K w{};for(int j=0;j<7;j++)w[j]=(kv.first>>(4*j))&15;
        int dim[6],st[6],N=1;
        for(int j=5;j>=0;j--){dim[j]=w[j+1]+1;st[j]=N;N*=dim[j];}
        vector<array<unsigned char,3>> tab(N);
        for(auto t:kv.second){
            int ix=0;for(int j=0;j<6;j++){
                int k=(t>>(4*j))&15;assert(k<dim[j]);ix+=k*st[j];
            }
            auto &z=tab[ix][t>>24];if(z<4)++z;
        }
        for(int j=0;j<6;j++)for(int ix=st[j];ix<N;ix++)if(ix/st[j]%dim[j])
            for(int t=0;t<3;t++)
                tab[ix][t]=min(4,tab[ix][t]+tab[ix-st[j]][t]);
        auto sum=[&](int ix){return tab[ix][0]+tab[ix][1]+tab[ix][2];};
        for(int ix=0;ix<N;ix++)if(sum(ix)==3){
            int h=0;for(auto y:tab[ix])h+=bool(y);++S.cells[h];
            K b{},g{};bool mx=true;
            for(int j=5;j>=0;j--){
                int d=ix/st[j]%dim[j];
                if(d+1<dim[j]&&sum(ix+st[j])==3){mx=false;break;}
                b[j]=b[j+1]+d;
            }
            if(!mx)continue;
            ++S.maxima[h];for(int j=0;j<7;j++)g[j]=b[j]+w[j];
            int B[3];Z D[6],F2=0,H=-1,G=-1;int nd=0;bool zero=false;
            for(int i=0;i<3;i++){
                K t=a;++t[E[i]];B[i]=lr(7,b,t,g);assert(B[i]==tab[ix][i]);
            }
            for(int i=0;i<3;i++)for(int j=i;j<3;j++){
                K t=mul(a,2);++t[E[i]];++t[E[j]];
                Z z=lr(7,mul(b,2),t,mul(g,2));D[nd++]=z;F2+=z;
                if(i!=j&&(!B[i]||!B[j])){++S.zmix;zero|=z!=0;}
                if(h==2&&i!=j&&B[i]&&B[j])H=z;
            }
            if(h==3){
                K t=mul(a,3);for(int i:E)++t[i];
                G=lr(7,mul(b,3),t,mul(g,3));S.G1+=G==1;
            }
            S.H2+=H==2;S.F5+=F2==5;S.F6+=F2==6;
            bool exc=zero||(F2!=5&&F2!=6)||(h==2&&H!=2)||(h==3&&G!=1);
            static bool seen[4]{};
            if(exc||!seen[h]){
                K A{},B8{},V{};A[0]=a[0]+firstgap;B8[0]=b[0]+2;V[0]=A[0]+B8[0]-1;
                for(int j=0;j<7;j++){A[j+1]=a[j];B8[j+1]=b[j];V[j+1]=g[j];}
                cout<<(exc?"EXCEPTION ":"example ");show(A,8);show(B8,8);show(V,8);
                cout<<" E=";for(int i:E)cout<<i+1<<",";
                cout<<" parents=";for(int x:B)cout<<x<<",";
                cout<<" doubled=";for(Z x:D)cout<<x<<",";
                cout<<" H="<<H<<" G="<<G<<" direct=";
                for(int m:{1,2,3}){
                    Z z=lr(8,mul(A,m),mul(B8,m),mul(V,m));
                    assert(m>2||z==(m==1?3:F2));cout<<z<<",";
                }
                cout<<endl;seen[h]=true;if(exc)exit(0);
            }
        }
    }
    ++S.shapes;return true;
 }
};
int main(){
 int width=-1;Stats S{};K a{};
 while(cin>>a[0]){
    for(int j=1;j<7;j++)cin>>a[j];
    if(width!=a[0]){if(width>=0)S.print(width,"COMPLETE");S={};width=a[0];}
    Scan t;t.a=a;
    if(Clock::now()>stop||!t.run(S)){
        S.print(width,"PARTIAL (includes completed weights of unfinished shape)");
        cout<<"first unfinished alpha=";show(a,7);cout<<endl;return 0;
    }
 }
 if(width>=0)S.print(width,"COMPLETE");
}
'''
shapes = sorted(a for v in itertools.combinations_with_replacement(range(7),6)
                if len(set(a := tuple(reversed(v))+(0,))) in (3,4))
data = "".join(" ".join(map(str,a))+"\n" for a in shapes)
with tempfile.TemporaryDirectory(prefix="lr_three_top_") as tmp:
    path=Path(tmp)
    (path/"scan.cpp").write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3",
                    str(path/"scan.cpp"),"-o",str(path/"scan")],check=True)
    subprocess.run([str(path/"scan")],input=data,text=True,check=True)
```
