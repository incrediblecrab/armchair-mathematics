```python
import itertools, shutil, subprocess, tempfile
from pathlib import Path

# Self-contained: no files from an earlier run are needed.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using K=array<int,8>;
using Z=long long;
using Clock=chrono::steady_clock;
const auto deadline=Clock::now()+chrono::seconds(235);
K scale(K a,int m){for(int &x:a)x*=m;return a;}
void show(K a,int n){cout<<"(";for(int i=0;i<n;i++)cout<<(i?",":"")<<a[i];cout<<")";}

struct LR{
    int n,a[8]{},b[16]{},v[8]{},u[9][8]{},p[8][8]{};
    Z ans=0;
    void row(int i);
    void fill(int i,int j,int s,const int*l,const int*h,const int*ls,const int*hs){
        if(j>i){row(i+1);return;}
        int left=v[i]-a[i]-s;
        int low=max(l[j],left-hs[j+1]),high=min(h[j],left-ls[j+1]);
        if(i)high=min(high,a[i-1]-a[i]+(j?p[i-1][j-1]:0)-s);
        for(int z=low;z<=high;z++){
            p[i][j]=s+z;u[i+1][j]=u[i][j]+z;
            fill(i,j+1,s+z,l,h,ls,hs);
        }
    }
};
void LR::row(int i){
    if(i==n){++ans;return;}
    int l[8]{},h[8]{},ls[9]{},hs[9]{};
    for(int j=i;j>=0;j--){
        l[j]=max(0,b[j+n-1-i]-u[i][j]);
        h[j]=b[j]-u[i][j];
        if(j)h[j]=min(h[j],u[i][j-1]-u[i][j]);
        if(l[j]>h[j])return;
        ls[j]=l[j]+ls[j+1];hs[j]=h[j]+hs[j+1];
    }
    int w=v[i]-a[i];
    if(ls[0]<=w&&w<=hs[0])fill(i,0,0,l,h,ls,hs);
}
Z lr(int n,K a,K b,K v){
    LR z{};z.n=n;int balance=0;
    for(int i=0;i<n;i++){
        if(a[i]<0||b[i]<0||v[i]<a[i]||v[i]-a[i]>b[0])return 0;
        if(i&&(a[i]>a[i-1]||b[i]>b[i-1]||v[i]>v[i-1]))return 0;
        z.a[i]=a[i];z.b[i]=b[i];z.v[i]=v[i];balance+=v[i]-a[i]-b[i];
    }
    if(!balance)z.row(0);
    return z.ans;
}

struct Search{
    K b{},wt{},need{};
    vector<pair<int,int>> cells;
    int tab[7][9]{},height[9]{};
    map<K,map<K,int>> signatures;
    void walk(int k){
        if(k==(int)cells.size()){signatures[wt][need]++;return;}
        int i=cells[k].first,j=cells[k].second;
        int lo=i?tab[i-1][j]+1:0;
        int hi=min(7-height[j]+i,j+1<b[i]?tab[i][j+1]:6);
        for(int x=lo;x<=hi;x++){
            tab[i][j]=x;++wt[x];
            int old=0;
            if(x){old=need[x-1];need[x-1]=max(old,wt[x]-wt[x-1]);}
            walk(k+1);
            if(x)need[x-1]=old;
            --wt[x];
        }
    }
    bool run(){
        for(int i=0;i<7;i++)for(int j=b[i]-1;j>=0;j--){cells.emplace_back(i,j);height[j]++;}
        walk(0);
        set<K> W;
        for(auto &kv:signatures)for(int i=0;i<7;i++){K w=kv.first;++w[i];W.insert(w);}
        map<array<int,3>,Z> hist; // number of positive parents, F(2), balanced G (-1 if inapplicable)
        map<int,Z> eligible_hist;
        Z zero_mixed=0,zero_mixed_positive=0;int done=0;
        static set<pair<int,int>> examples;
        for(K w:W){
            if(Clock::now()>deadline)break;
            int dim[6],st[6],N=1;
            for(int k=5;k>=0;k--){st[k]=N;dim[k]=w[k+1]+1;N*=dim[k];}
            vector<array<int,7>> base(N);
            for(int i=0;i<7;i++)if(w[i]){
                K u=w;--u[i];auto it=signatures.find(u);if(it==signatures.end())continue;
                for(auto &kv:it->second){
                    int idx=0;
                    for(int k=0;k<6;k++){
                        int d=max(0,kv.first[k]-(k==i)+(k+1==i));
                        assert(d<dim[k]);idx+=d*st[k];
                    }
                    base[idx][i]+=kv.second;
                }
                for(int k=0;k<6;k++)for(int ix=st[k];ix<N;ix++)
                    if((ix/st[k])%dim[k])base[ix][i]+=base[ix-st[k]][i];
            }
            for(int ix=0;ix<N;ix++){
                int sum=0;for(int x:base[ix])sum+=x;
                if(sum!=3&&sum-base[ix][0]!=3)continue;
                K d{},a{},g{};bool valid=true;
                for(int k=5;k>=0;k--){
                    d[k]=ix/st[k]%dim[k];a[k]=a[k+1]+d[k];
                    if(d[k]+w[k]<w[k+1])valid=false;
                }
                if(!valid)continue;
                for(int i=0;i<7;i++)g[i]=a[i]+w[i];
                for(int firstgap=0;firstgap<=1;firstgap++){
                    if(sum-(firstgap?0:base[ix][0])!=3)continue;
                    vector<int>E,P;K parents{};
                    for(int i=0;i<7;i++)if(w[i]&&(i?d[i-1]:firstgap)){
                        E.push_back(i);K t=a;++t[i];
                        parents[i]=lr(7,t,b,g);assert(parents[i]==base[ix][i]);
                        if(parents[i])P.push_back(i);
                    }
                    assert(parents[0]+parents[1]+parents[2]+parents[3]+parents[4]+parents[5]+parents[6]==3);
                    Z total=0;bool newmix=false;vector<Z> doubled;
                    for(int i:E)for(int j:E)if(i<=j){
                        K t=scale(a,2);++t[i];++t[j];
                        Z z=lr(7,t,scale(b,2),scale(g,2));total+=z;doubled.push_back(z);
                        if(i!=j&&(!parents[i]||!parents[j])){
                            ++zero_mixed;if(z){++zero_mixed_positive;newmix=true;}
                        }
                    }
                    Z G=-1;
                    if(P.size()==3){
                        K t=scale(a,3);for(int i:P)++t[i];
                        G=lr(7,t,scale(b,3),scale(g,3));
                    }
                    ++hist[{(int)P.size(),(int)total,(int)G}];++eligible_hist[E.size()];
                    bool unusual=total<5||total>6||G>1||newmix;
                    if(unusual||examples.insert({(int)P.size(),(int)total}).second){
                        K A{},B{},V{};A[0]=a[0]+firstgap;B[0]=b[0]+2;V[0]=A[0]+B[0]-1;
                        for(int i=0;i<7;i++){A[i+1]=a[i];B[i+1]=b[i];V[i+1]=g[i];}
                        Z f1=lr(8,A,B,V),f2=lr(8,scale(A,2),scale(B,2),scale(V,2));
                        Z f3=lr(8,scale(A,3),scale(B,3),scale(V,3));
                        assert(f1==3&&f2==total);
                        cout<<(unusual?"INSPECT ":"example ");show(A,8);show(B,8);show(V,8);
                        cout<<" E(1-based)=";for(int i:E)cout<<i+1<<",";
                        cout<<" parents=";show(parents,7);cout<<" doubled=";
                        for(Z z:doubled)cout<<z<<",";
                        cout<<" G="<<G<<" direct="<<f1<<","<<f2<<","<<f3<<endl;
                        if(unusual)return false;
                    }
                }
            }
            ++done;
        }
        cout<<(done==(int)W.size()?"COMPLETE ":"PARTIAL ");show(b,7);
        cout<<" weights="<<done<<"/"<<W.size()<<" hist[(#pos,F2,G)]=";
        for(auto kv:hist)cout<<"("<<kv.first[0]<<","<<kv.first[1]<<","<<kv.first[2]<<"):"<<kv.second<<" ";
        cout<<" #eligible:";for(auto kv:eligible_hist)cout<<kv.first<<":"<<kv.second<<" ";
        cout<<" mixed-with-zero-parent="<<zero_mixed<<" positive="<<zero_mixed_positive<<endl;
        return done==(int)W.size();
    }
};
int main(){
    K b{};while(cin>>b[0]){
        for(int i=1;i<7;i++)cin>>b[i];
        if(Clock::now()>deadline)break;
        Search s;s.b=b;if(!s.run())break;
    }
}
'''
front = [(3,2,2,1,1,0,0),(3,3,2,2,1,1,0),(4,3,2,2,1,1,0)]
shapes = [tuple(reversed(t))+(0,) for t in itertools.combinations_with_replacement(range(5),6)]
shapes = sorted((b for b in shapes if b[0] and sum(b.count(x)*(b.count(x)-1)//2 for x in set(b))<=9),
                key=lambda b:(sum(b),b))
data = "".join(" ".join(map(str,b))+"\n" for b in dict.fromkeys(front+shapes))
with tempfile.TemporaryDirectory(prefix="lr_top_") as tmp:
    path=Path(tmp)
    (path/"top.cpp").write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3",str(path/"top.cpp"),"-o",str(path/"top")],check=True)
    subprocess.run([str(path/"top")],input=data,text=True,check=True)
```
