```python
# Extend the single-generator stage beyond central rank four. For an
# indecomposable semistable real generator every proper Weyl inequality
# is strict: equality gives a common reducing subspace. The same test
# applies to the two-index Horn inequalities and their duals. These are
# only prefilters; LR counts and decomposability are checked separately.
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;
using P=array<int,12>;
using B=array<P,3>;
using Clock=chrono::steady_clock;
const int r=8;
Clock::time_point begin_;
double elapsed(){return chrono::duration<double>(Clock::now()-begin_).count();}

struct LR {
    int n,limit,found=0,m;
    P L,C,N,u{};
    array<P,12> T{};
    void row(int i){
        if(found>=limit)return;
        if(i==n){if(u==C)++found;return;}
        int need=N[i]-L[i],k=min(m,i+1);
        P cap{}; int tail[13]={};
        for(int j=k-1;j>=0;--j){
            cap[j]=min(C[j]-u[j],j?u[j-1]-u[j]:need);
            tail[j]=tail[j+1]+cap[j];
        }
        auto fill=[&](auto&& self,int j,int rem,int room)->void{
            if(found>=limit||rem>tail[j])return;
            if(j==k){
                if(rem)return;
                for(int l=0;l<k;++l)u[l]+=T[i][l];
                row(i+1);
                for(int l=0;l<k;++l)u[l]-=T[i][l];
                return;
            }
            int hi=min({room,rem,cap[j]});
            for(int z=max(0,rem-tail[j+1]);z<=hi&&found<limit;++z){
                T[i][j]=z;
                self(self,j+1,rem-z,room-z+(i?T[i-1][j]:0));
            }
        };
        fill(fill,0,need,i?L[i-1]-L[i]:need);
    }
    int operator()(int rank,const P& l,const P& c,const P& v,int stop){
        n=rank;L=l;C=c;N=v;limit=stop;found=0;u={};T={};
        int s=0;
        for(int i=0;i<n;++i){
            if(max(L[i],C[i])>N[i])return 0;
            s+=L[i]+C[i]-N[i];
        }
        if(s)return 0;
        m=n;while(m&&!C[m-1])--m;
        row(0);return found;
    }
};
int lr(int n,const P& l,const P& c,const P& v,int stop=1){
    return LR{}(n,l,c,v,stop);
}
struct Shape{P a;int sum,sq;};
vector<Shape> shapes(int n,int minimum,bool normalize){
    vector<Shape> out;
    P a{};
    auto build=[&](auto&& self,int i,int hi)->void{
        if(i==n){
            int s=0,q=0,f[9]={};
            for(int j=0;j<n;++j){s+=a[j];++f[a[j]];}
            for(int z:f)q+=z*z;
            out.push_back({a,s,q});return;
        }
        if(normalize&&i==n-1){a[i]=0;self(self,i+1,0);return;}
        for(int z=minimum;z<=hi;++z){a[i]=z;self(self,i+1,z);}
    };
    build(build,0,r);
    return out;
}
struct Rule{int a,b,c,d,e,f;};
vector<Rule> twoindex(int n){
    vector<Rule> rules;
    for(int a=0;a<n;++a)for(int b=a+1;b<n;++b)
    for(int c=0;c<n;++c)for(int d=c+1;d<n;++d)
    for(int t=0;t<=min(b-a-1,d-c-1);++t){
        int e=a+c+t,f=b+d-1-t;
        if(f<n)rules.push_back({a,b,c,d,e,f});
    }
    return rules;
}
bool strict2(const P& L,const P& C,const P& N,const vector<Rule>& rules,int n){
    for(auto h:rules){
        if(N[h.e]+N[h.f]>=L[h.a]+L[h.b]+C[h.c]+C[h.d])return false;
        int k=n-1;
        if(N[k-h.e]+N[k-h.f]<=L[k-h.a]+L[k-h.b]+C[k-h.c]+C[k-h.d])return false;
    }
    return true;
}
struct Split{P a,b;int sum;};
vector<Split> splits(const P& A,int n,int k){
    set<pair<P,P>> seen;
    vector<Split> out;
    for(unsigned s=1;s<(1u<<n);++s){
        if(__builtin_popcount(s)!=k)continue;
        P a{},b{};
        int ia=0,ib=0,w=0;
        for(int i=0;i<n;++i)if((s>>i)&1){a[ia++]=A[i];w+=A[i];}else b[ib++]=A[i];
        if(seen.emplace(a,b).second)out.push_back({a,b,w});
    }
    return out;
}
bool decomposes(const P& L,const P& C,const P& N,int n){
    for(int k=1;k<=n/2;++k){
        auto A=splits(L,n,k),B=splits(C,n,k),D=splits(N,n,k);
        for(auto& a:A)for(auto& b:B)for(auto& d:D)
            if(a.sum+b.sum==d.sum&&lr(k,a.a,b.a,d.a)&&lr(n-k,a.b,b.b,d.b))return true;
    }
    return false;
}
const B seed={P{6,4,4,3,3,3},P{6,6,3,3,3,1,1},P{9,7,7,7,7,3,3,3}};
int seedplus(const B& G,int n){
    B X=seed;
    for(int j=0;j<3;++j)for(int i=0;i<n;++i)
        for(int h=0;h<G[j][i];++h)++X[j][h];
    return lr(r,X[0],X[1],X[2],4);
}
void show(const B& x,int n){
    cout<<" (";
    for(int j=0;j<3;++j){
        cout<<(j?",(":"(");
        for(int i=0;i<n&&x[j][i];++i)cout<<(i?",":"")<<x[j][i];
        cout<<")";
    }
    cout<<")";
}
bool scan(int n,int seconds){
    auto inputs=shapes(n,0,true), outputs=shapes(n,1,false);
    map<pair<int,int>,vector<P>> groups;
    for(auto& v:outputs)groups[{v.sum,v.sq}].push_back(v.a);
    vector<vector<const vector<P>*>> lookup(2*n*r+1,vector<const vector<P>*>(n*n+3,nullptr));
    for(auto& item:groups)lookup[item.first.first][item.first.second]=&item.second;
    auto rules=twoindex(n);
    long long pass1=0,pass2=0,lr1=0,normKeep=0;
    set<B> keep;
    for(size_t li=0;li<inputs.size();++li){
        if(elapsed()>seconds){
            cout<<"rank "<<n<<" incomplete: "<<li<<"/"<<inputs.size()
                <<" normalized first inputs; survivors so far "<<keep.size()<<endl;
            return false;
        }
        auto &l=inputs[li];
        if(!l.a[0])continue;
        for(size_t ci=li;ci<inputs.size();++ci){
            auto &c=inputs[ci];
            int q=n*n+2-l.sq-c.sq;
            if(q<n||q>n*n)continue;
            auto bucket=lookup[l.sum+c.sum][q];
            if(!bucket)continue;
            int lo0=1,hin=r;
            for(int i=0;i<n;++i){
                int z=l.a[i]+c.a[n-1-i];
                lo0=max(lo0,z+1);hin=min(hin,z-1);
            }
            if(lo0>r||hin<1)continue;
            P lo,hi;
            lo.fill(1);hi.fill(r);
            bool possible=true;
            for(int k=0;k<n;++k){
                for(int i=0;i<=k;++i)hi[k]=min(hi[k],l.a[i]+c.a[k-i]-1);
                for(int i=k;i<n;++i)lo[k]=max(lo[k],l.a[i]+c.a[n-1+k-i]+1);
                if(lo[k]>hi[k]){possible=false;break;}
            }
            if(!possible)continue;
            for(const auto& v:*bucket){
                bool ok=true;
                for(int k=0;k<n;++k)if(v[k]<lo[k]||v[k]>hi[k]){ok=false;break;}
                if(!ok)continue;
                ++pass1;
                if(n>=4&&!strict2(l.a,c.a,v,rules,n))continue;
                ++pass2;
                if(lr(n,l.a,c.a,v,2)!=1)continue;
                ++lr1;
                bool checked=false,split=false,survives=false;
                for(int s=0;s<=r-v[0];++s)for(int t=0;t+s<=r-v[0];++t){
                    B g={l.a,c.a,v};
                    for(int i=0;i<n;++i){g[0][i]+=s;g[1][i]+=t;g[2][i]+=s+t;}
                    for(int swapflag=0;swapflag<2;++swapflag){
                        if(swapflag)swap(g[0],g[1]);
                        if(seedplus(g,n)==3){
                            if(!checked){split=decomposes(l.a,c.a,v,n);checked=true;}
                            if(!split&&keep.insert(g).second){
                                survives=true;
                                if(n>=5){cout<<"new rank "<<n<<" survivor";show(g,n);cout<<endl;}
                            }
                        }
                    }
                }
                if(survives)++normKeep;
            }
        }
    }
    cout<<"rank "<<n<<" COMPLETE: normalized unordered Weyl-strict "<<pass1
        <<", also two-index-strict "<<pass2<<", coefficient one "<<lr1
        <<"; normalized surviving shapes "<<normKeep
        <<", distinct actual ordered indecomposable single survivors "<<keep.size()
        <<"; seconds "<<elapsed()<<endl;
    if(n==3&&keep.size()!=7)abort();
    if(n==4&&keep.size()!=2)abort();
    return true;
}
int main(){
    begin_=Clock::now();
    if(lr(8,seed[0],seed[1],seed[2],4)!=3)return 1;
    for(int n=3;n<=11;++n)if(!scan(n,254))break;
}
'''
compiler = which("c++") or which("g++") or which("clang++")
if compiler is None:
    print("C++ compiler unavailable; higher-central-rank scan not run")
else:
    with TemporaryDirectory(prefix="lr_real_roots_") as tmp:
        p = Path(tmp)
        (p/"scan.cpp").write_text(src)
        run([compiler,"-O3","-std=c++17",str(p/"scan.cpp"),"-o",str(p/"scan")],check=True)
        run([str(p/"scan")],check=True,timeout=275)
```
