```python
import pathlib
import shutil
import subprocess
import tempfile

source = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std;

using P = array<int,20>;
int len(const P& p) { int n=0; while(n<20 && p[n]) ++n; return n; }
int wt(const P& p) { return accumulate(p.begin(),p.end(),0); }
void show(const P& p) {
    cout<<"("; for(int i=0;i<len(p);++i) cout<<(i?",":"")<<p[i]; cout<<")";
}
P scale(P p,int m) { for(auto& x:p) x*=m; return p; }

// u is the shape after the first s letters; prev is the preceding strip.
// Horizontal interlacing enforces column strictness.  For the lattice word,
// current letters through row i cannot outnumber preceding letters above i.
struct LR {
    const P &b,&v;
    int n,h,cap,found=0;
    void walk(int s,const P& u,const P& prev) {
        P lo,hi,sl,sh,prefix,x,q;
        int p=0,remaining=h-1-s;
        sl[n]=sh[n]=0;
        for(int i=0;i<n;++i) {
            prefix[i]=s?p:b[s];
            if(s) p+=prev[i];
        }
        for(int i=n-1;i>=0;--i) {
            lo[i]=max(0,(i+remaining<n?v[i+remaining]:0)-u[i]);
            hi[i]=min(v[i],i?u[i-1]:v[i])-u[i];
            if(lo[i]>hi[i]) return;
            sl[i]=sl[i+1]+lo[i]; sh[i]=sh[i+1]+hi[i];
        }
        if(b[s]<sl[0] || b[s]>sh[0]) return;
        auto fill=[&](auto&& self,int i,int left)->void {
            if(i==n) {
                if(s+1==h) ++found;
                else walk(s+1,q,x);
                return;
            }
            int low=max(lo[i],left-sh[i+1]);
            int high=min({hi[i],left-sl[i+1],prefix[i]-(b[s]-left)});
            for(int t=low;t<=high && found<cap;++t) {
                x[i]=t; q[i]=u[i]+t; self(self,i+1,left-t);
            }
        };
        fill(fill,0,b[s]);
    }
};
int lr(const P& a,const P& b,const P& v,int cap=2) {
    int n=len(v),h=len(b);
    if(h>len(a) || (h==len(a) && wt(b)>wt(a))) return lr(b,a,v,cap);
    if(wt(v)!=wt(a)+wt(b) || len(a)>n || n>len(a)+h) return 0;
    if(!h) return a==v;
    for(int k=0;k<n;++k) {
        if(v[k]<max(a[k],b[k])) return 0;
        for(int i=0;i<=k;++i) if(v[k]>a[i]+b[k-i]) return 0;
    }
    LR f{b,v,n,h,cap}; f.walk(0,a,P{}); return f.found;
}
struct Target { P t; array<int,3> r; };
void stack(const P& a,const P& b,P& d,P& o) {
    int k=len(a),z=b[0];
    for(int i=0;i<k;++i) { d[i]=z+1; o[i]=d[i]+a[i]; }
    d[k]=z; o[k]=z+1;
    for(int i=0;i<len(b);++i) o[k+1+i]=b[i];
}
void certificate(const P& a,const P& b,const Target& g) {
    P d{},o{}; stack(a,b,d,o);
    cout<<"A=";show(a);cout<<" B=";show(b);cout<<" tau=";show(g.t);
    cout<<" Delta=";show(d);cout<<" Omega=";show(o);
    for(int m=1;m<=3;++m) {
        cout<<" M"<<m<<"_Pieri=[";
        int total=0;
        for(int i=0;i<=m;++i) for(int j=0;j<=m-i;++j) {
            P v=scale(g.t,m);
            v[g.r[0]]-=i; v[g.r[1]]-=j; v[g.r[2]]-=m-i-j;
            int c=lr(scale(a,m),scale(b,m),v,1000000000);
            assert(c<1000000000);
            cout<<((i||j)?",":"")<<c; total+=c;
        }
        cout<<"]";
        int direct=lr(scale(d,m),scale(g.t,m),scale(o,m),total+1);
        assert(direct==total); cout<<" direct="<<direct;
    }
    cout<<endl;
}
int main() {
    assert(lr(P{2,1},P{2,1},P{3,2,1},10)==2);
    assert(lr(P{3,2,1},P{2,1,1},P{4,3,2,1},10)==3);
    const int W=6,L=4;
    vector<P> shapes;
    for(int a=1;a<=W;++a) for(int b=0;b<=a;++b)
      for(int c=0;c<=b;++c) for(int d=0;d<=c;++d) shapes.push_back(P{a,b,c,d});
    vector<vector<Target>> targets(2*L*W+2);
    // All three deletions must occur in A*B.  A deletion away from the top
    // preserves the width, and one away from the bottom preserves the height.
    for(int x=3;x<=2*W;++x) for(int y=2;y<x;++y) for(int z=1;z<y;++z)
      for(int u=1;u<=2*L-2;++u) for(int v=1;u+v<=2*L-1;++v)
       for(int w=1;u+v+w<=2*L;++w) {
          P t{}; fill_n(t.begin(),u,x); fill_n(t.begin()+u,v,y);
          fill_n(t.begin()+u+v,w,z);
          if(wt(t)<int(targets.size()))
            targets[wt(t)].push_back({t,{u-1,u+v-1,u+v+w-1}});
       }

    long long pairs=0,tested=0,hits=0;
    array<long long,10> byTau{},byStack{};
    int maxTau=0; P sampleA{},sampleB{}; Target sample{};
    auto start=chrono::steady_clock::now();
    for(size_t ia=0;ia<shapes.size();++ia) {
        const P& a=shapes[ia];
        for(size_t ib=0;ib<=ia;++ib) {
            const P& b=shapes[ib];
            int rank=len(a)+len(b)+1;
            if(rank<=5) continue;
            ++pairs;
            for(const auto& g:targets[wt(a)+wt(b)+1]) {
                int n=len(g.t);
                if(n>=rank || n<max(len(a),len(b)) || g.t[0]>a[0]+b[0]) continue;
                ++tested;
                bool ok=true;
                for(int r:g.r) {
                    P v=g.t; --v[r];
                    if(lr(a,b,v)!=1) {ok=false;break;}
                }
                if(!ok) continue;
                P central=scale(g.t,3);
                for(int r:g.r) --central[r];
                int C=lr(scale(a,3),scale(b,3),central);
                assert(C>=1);
                ++hits; ++byTau[n]; ++byStack[rank];
                if(C>=2) {
                    cout<<"CENTRAL EXCESS at pair "<<ia<<","<<ib<<endl;
                    certificate(a,b,g); return 0;
                }
                if(n>maxTau) {maxTau=n;sampleA=a;sampleB=b;sample=g;}
            }
        }
        bool endWidth=ia+1==shapes.size() || shapes[ia+1][0]!=a[0];
        double sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();
        if(endWidth || sec>235)
            cout<<"through shape "<<ia+1<<"/"<<shapes.size()<<" width="<<a[0]
                <<" cumulative pairs="<<pairs<<" targets_after_size_bounds="<<tested
                <<" three_unit_corners="<<hits<<" C>=2:0 sec="<<sec<<endl;
        if(sec>235) break;
    }
    cout<<"hits by tau length:"; for(int i=3;i<=8;++i) cout<<" "<<i<<":"<<byTau[i];
    cout<<"\nhits by stack rank:"; for(int i=6;i<=9;++i) cout<<" "<<i<<":"<<byStack[i];
    cout<<endl;
    if(maxTau) certificate(sampleA,sampleB,sample);
}
"""
compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if compiler is None:
    print("No C++ compiler; use a pure-Python strip search next.")
else:
    with tempfile.TemporaryDirectory() as td:
        src = pathlib.Path(td) / "corner.cpp"
        exe = pathlib.Path(td) / "corner"
        src.write_text(source)
        subprocess.run([compiler, "-std=c++17", "-O3", str(src), "-o", str(exe)], check=True)
        subprocess.run([str(exe)], check=True, timeout=278)
```
