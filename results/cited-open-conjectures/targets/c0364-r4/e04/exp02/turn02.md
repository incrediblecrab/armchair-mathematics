```python
import pathlib
import shutil
import subprocess
import tempfile

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using P=array<int,24>;
int length(const P& p){return find(p.begin(),p.end(),0)-p.begin();}
int sizep(const P& p){return accumulate(p.begin(),p.end(),0);}
int jumps(const P& p){int k=0;for(int i=0;p[i];++i)k+=p[i]>p[i+1];return k;}
P scale(P p,int m){for(int& x:p)x*=m;return p;}
void print(const P& p){cout<<"(";for(int i=0;p[i];++i)cout<<(i?",":"")<<p[i];cout<<")";}

struct Count {
    const P &a,&b,&v;
    int n,h,cap,ans=0;
    array<P,24> low{},high{};
    // After s strips, q occurs in a*b[:s] and v occurs in q*b[s:].
    // Bound each q_i by the upper and lower Weyl inequalities in both products.
    bool bounds(){
        for(int s=1;s<=h;++s)for(int i=0;i<n;++i){
            int l=a[i],u=v[i];
            for(int j=0;j<n;++j){
                int pre=j<s?b[j]:0,tail=b[j+s];
                if(i+j<n)l=max(l,v[i+j]-tail);
                if(i+j>=n-1)u=min(u,v[i+j-(n-1)]-tail);
                if(j<=i)u=min(u,a[i-j]+pre);
                if(i+n-1-j<n)l=max(l,a[i+n-1-j]+pre);
            }
            low[s][i]=l;high[s][i]=u;
            if(l>u)return false;
        }
        return true;
    }
    void visit(int s,const P& u,const P& prev){
        P lo,hi,sl,sh,prefix,q,x;
        sl[n]=sh[n]=0;
        int p=0;
        for(int i=0;i<n;++i){
            prefix[i]=s?p:b[s];
            if(s)p+=prev[i];
        }
        for(int i=n-1;i>=0;--i){
            lo[i]=max(0,low[s+1][i]-u[i]);
            hi[i]=min(i?u[i-1]:v[i],high[s+1][i])-u[i];
            if(lo[i]>hi[i])return;
            sl[i]=sl[i+1]+lo[i];sh[i]=sh[i+1]+hi[i];
        }
        if(b[s]<sl[0]||b[s]>sh[0])return;
        auto fill=[&](auto&& self,int i,int left)->void{
            if(i==n){
                if(s+1==h)++ans;
                else visit(s+1,q,x);
                return;
            }
            int l=max(lo[i],left-sh[i+1]);
            int tmax=min({hi[i],left-sl[i+1],prefix[i]-b[s]+left});
            for(int t=l;t<=tmax&&ans<cap;++t){
                x[i]=t;q[i]=u[i]+t;self(self,i+1,left-t);
            }
        };
        fill(fill,0,b[s]);
    }
};
int lr(const P& a,const P& b,const P& v,int cap=2){
    int n=length(v),h=length(b),k=length(a);
    if(h>k||(h==k&&sizep(b)>sizep(a)))return lr(b,a,v,cap);
    if(sizep(a)+sizep(b)!=sizep(v)||k>n||n>k+h)return 0;
    if(!h)return a==v;
    for(int i=0;i<n;++i)if(v[i]<max(a[i],b[i]))return 0;
    Count f{a,b,v,n,h,cap};
    if(f.bounds())f.visit(0,a,P{});
    return f.ans;
}
struct T{P t;array<int,3> r;int n;};
void cert(const P& a,const P& b,const T& g){
    P d{},o{};int k=length(a);
    for(int i=0;i<k;++i){d[i]=b[0]+1;o[i]=d[i]+a[i];}
    d[k]=b[0];o[k]=b[0]+1;
    for(int i=0;b[i];++i)o[k+1+i]=b[i];
    cout<<" A=";print(a);cout<<" B=";print(b);cout<<" tau=";print(g.t);
    cout<<" Delta=";print(d);cout<<" Omega=";print(o);
    for(int m=1;m<=3;++m){
        int total=0;cout<<" M"<<m<<"=[";
        for(int i=0;i<=m;++i)for(int j=0;j<=m-i;++j){
            P v=scale(g.t,m);v[g.r[0]]-=i;v[g.r[1]]-=j;v[g.r[2]]-=m-i-j;
            int c=lr(scale(a,m),scale(b,m),v,10000000);assert(c<10000000);
            total+=c;cout<<((i||j)?",":"")<<c;
        }
        cout<<"]";int c=lr(scale(d,m),scale(g.t,m),scale(o,m),total+1);
        assert(c==total);cout<<" direct="<<c;
    }
    cout<<endl;
}
int main(){
    assert(lr(P{2,1},P{2,1},P{3,2,1},9)==2);
    assert(lr(P{3,2,1},P{2,1,1},P{4,3,2,1},9)==3);
    auto start=chrono::steady_clock::now();
    auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    vector<pair<int,int>> done;
    // Each unordered (A,B) is assigned to its first containing box.
    for(auto [L,W]:vector<pair<int,int>>{{4,6},{7,3},{6,4},{5,5},{8,3},{5,6},{4,8},{6,5}}){
        vector<P> shapes;P p{};
        auto gen=[&](auto&& self,int i,int last)->void{
            if(i)shapes.push_back(p);
            if(i==L)return;
            for(int x=1;x<=last;++x){p[i]=x;self(self,i+1,x);}
            p[i]=0;
        };
        gen(gen,0,W);
        vector<vector<T>> ts(2*L*W+2);
        for(int x=3;x<=2*W;++x)for(int y=2;y<x;++y)for(int z=1;z<y;++z)
        for(int i=1;i<=2*L-2;++i)for(int j=1;i+j<2*L;++j)
        for(int k=1;i+j+k<=2*L;++k){
            int N=i*x+j*y+k*z;if(N>2*L*W+1)continue;
            P t{};fill_n(t.begin(),i,x);fill_n(t.begin()+i,j,y);fill_n(t.begin()+i+j,k,z);
            ts[N].push_back({t,{i-1,i+j-1,i+j+k-1},i+j+k});
        }
        long long pairs=0,hits=0,complex=0;array<long long,24> ranks{};
        P sa{},sb{};T sg{};int best=-1;
        for(int ai=0;ai<(int)shapes.size();++ai)for(int bi=0;bi<=ai;++bi){
            const auto &a=shapes[ai],&b=shapes[bi];
            int la=length(a),lb=length(b),l=max(la,lb),w=max(a[0],b[0]),R=1+la+lb;
            if(R<=5)continue;
            bool old=false;for(auto [ll,ww]:done)if(l<=ll&&w<=ww)old=true;
            if(old)continue;
            ++pairs;
            if((pairs%128)==0&&elapsed()>237){
                cout<<"PARTIAL "<<L<<"x"<<W<<" pairs_finished="<<pairs-1<<" unit="<<hits
                    <<" both_3jumps="<<complex<<" excess=0"<<endl;
                return 0;
            }
            P hi{},lo{};
            for(int i=0;i<R-1;++i){
                hi[i]=a[0]+b[0];lo[i]=max(a[i],b[i]);
                for(int j=0;j<=i;++j)hi[i]=min(hi[i],a[j]+b[i-j]);
            }
            for(const auto& g:ts[sizep(a)+sizep(b)+1]){
                if(g.n>=R||g.n<l||g.t[0]>hi[0])continue;
                bool ok=true;
                for(int i=0;i<g.n&&ok;++i)ok=lo[i]<=g.t[i]&&g.t[i]<=hi[i];
                for(int r:g.r)if(g.t[r]<=lo[r])ok=false;
                if(!ok)continue;
                for(int r:g.r){P t=g.t;--t[r];if(lr(a,b,t)!=1){ok=false;break;}}
                if(!ok)continue;
                P v=scale(g.t,3);for(int r:g.r)--v[r];
                int c=lr(scale(a,3),scale(b,3),v);
                assert(c>=1);
                if(c>=2){cout<<"EXCESS";cert(a,b,g);return 0;}
                ++hits;++ranks[R];
                if(min(jumps(a),jumps(b))>=3){
                    ++complex;int score=1000*g.n-sizep(g.t);
                    if(score>best){best=score;sa=a;sb=b;sg=g;}
                }
            }
        }
        if(done.empty())assert(hits==73851);
        cout<<"COMPLETE new-in-"<<L<<"x"<<W<<" pairs="<<pairs<<" unit="<<hits
            <<" both_3jumps="<<complex<<" excess=0 by_stack_rank=";
        for(int i=6;i<24;++i)if(ranks[i])cout<<i<<":"<<ranks[i]<<" ";
        cout<<" cumulative_seconds="<<elapsed()<<endl;
        if(best>=0&&L>=6&&done.size()<=2){cout<<"three-jump sample";cert(sa,sb,sg);}
        done.push_back({L,W});
    }
}
"""
# The Weyl suffix loop reads b[j+s] even past the alphabet; provide explicit zero padding.
src = src.replace("tail=b[j+s]", "tail=j+s<h?b[j+s]:0")
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
with tempfile.TemporaryDirectory() as td:
    path = pathlib.Path(td) / "search.cpp"
    binary = path.with_suffix("")
    path.write_text(src)
    subprocess.run([cc, "-O3", "-std=c++17", str(path), "-o", str(binary)], check=True)
    subprocess.run([str(binary)], check=True, timeout=278)
```
