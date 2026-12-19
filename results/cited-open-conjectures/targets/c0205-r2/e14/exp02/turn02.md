```python
from pathlib import Path
import json, shutil, subprocess

w = Path("/tmp/mader12_h0ba07zu")
hs, fs = json.loads((w/"classes.json").read_text())
import sys
sys.path.insert(0,str(w))
from common import canon, tr
reps = [(h,tuple(a)) for h in (10,11) for a in hs[str(h)] if tuple(a)<=canon(tr(a))]
(w/"input").write_text("".join(f"{h} {' '.join(map(str,a))}\n" for h,a in reps))
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using A6=array<int,6>;
using Z64=array<unsigned char,64>;
int pc[64],lo[64];
int sz(int s){return pc[s];}
A6 transpose(A6 a){
    A6 b{};for(int i=0;i<6;i++)for(int j=0;j<6;j++)
        if(a[i]>>j&1)b[j]|=1<<i;
    return b;
}
struct Opt {int i,j,w,u;};
struct Edge {int y,x;vector<Opt> opts;};
struct Side {
    A6 h,o{},other;
    int cap[64]{},neigh[64]{},ell;
    vector<vector<pair<int,int>>> req;
    long long leaves=0, halves=0, locally=0, possible=0;
    Side(A6 a,int l):h(a),other(transpose(a)),ell(l){
        for(int s=1;s<64;s++){
            int b=lo[s];
            neigh[s]=neigh[s&(s-1)]|h[b];
            // Internal matching, expansion on the heavy-index side,
            // and the number of zeros available at each individual index.
            cap[s]=min(6-sz(s),3-sz(s)+sz(neigh[s]));
            for(int i=0;i<6;i++)if(s>>i&1)cap[s]=min(cap[s],1+sz(h[i]));
        }
    }
    void requirements(const vector<Edge>& edges,bool first){
        for(auto &e:edges){
            int d[64];fill_n(d,64,7);
            for(auto q:e.opts){
                int s=first?q.i:q.j, k=first?q.w:q.u;
                d[s]=min(d[s],k);
            }
            req.emplace_back();
            for(int s=1;s<64;s++)if(d[s]<7){
                bool dom=false;
                for(int t=(s-1)&s;t;t=(t-1)&s)if(d[t]<=d[s]){dom=true;break;}
                if(!dom)req.back().emplace_back(s,d[s]);
            }
        }
        sort(req.begin(),req.end(),[](auto&a,auto&b){return a.size()<b.size();});
    }
    // o[i] is the set of six low-side labels missed by index i in the
    // diagonal-augmented internal block. Equal low labels are interchangeable.
    template<class Emit> void gen(int i,int ties,Emit &emit){
        if(i<6){
            for(int m=0;m<64;m++)if(sz(m)==1+sz(h[i]) && !((m>>1)&~m&ties)){
                o[i]=m;gen(i+1,ties&~(m^(m>>1)),emit);
            }
            return;
        }
        leaves++;
        A6 t=transpose(o),degrees{};int support=0;
        for(int v=0;v<6;v++){
            degrees[v]=sz(t[v])-2;
            if(degrees[v]<0||degrees[v]>3)return;
            support+=degrees[v]>0;
        }
        if(support<3)return;
        halves++;
        Z64 z{},c{};z[0]=63;c[0]=6;
        for(int s=1;s<64;s++){
            z[s]=z[s&(s-1)]&o[lo[s]];c[s]=sz(z[s]);
            if(c[s]>cap[s])return;
        }
        int fsum[64]{},common[64];common[0]=63;
        for(int s=1;s<64;s++){
            int p=s&(s-1),i=lo[s];
            common[s]=common[p]&t[i];fsum[s]=fsum[p]+degrees[i];
            if(6-sz(common[s])+min(ell,fsum[s])<sz(s)+3)return;
        }
        locally++;
        for(auto &r:req){
            bool ok=false;
            for(auto [s,k]:r)if(c[s]>=k){ok=true;break;}
            if(!ok)return;
        }
        possible++;
        emit(o,z,c,degrees);
    }
};
vector<Edge> options(Side &a,Side &b){
    vector<Edge> e;int ix[6][6];
    for(int y=0;y<6;y++)for(int x=0;x<6;x++)if(a.h[y]>>x&1){
        ix[y][x]=e.size();e.push_back({y,x,{}});
    }
    for(int i=1;i<64;i++)for(int j=1;j<64;j++){
        int hit=a.neigh[i]&j;
        if(sz(hit)!=1)continue;
        int x=lo[hit],tails=b.h[x]&i;
        if(sz(tails)!=1)continue;
        for(int w=0;w<=a.cap[i];w++){
            int u=10-sz(i)-sz(j)-w;
            if(u>=0&&u<=b.cap[j])e[ix[lo[tails]][x]].opts.push_back({i,j,w,u});
        }
    }
    return e;
}
void init(){
    for(int i=1;i<64;i++){pc[i]=__builtin_popcount(i);lo[i]=__builtin_ctz(i);}
}
'''
(w/"engine.hpp").write_text(src)
main=r'''
#include "engine.hpp"
int main(){
    init();int h; A6 H;
    while(scanf("%d",&h)==1){
        for(int &v:H)if(scanf("%d",&v)!=1)return 2;
        Side y(H,h-6),x(transpose(H),h-6);
        auto e=options(y,x);y.requirements(e,true);x.requirements(e,false);
        auto nop=[](auto&,auto&,auto&,auto&){};
        y.gen(0,31,nop);x.gen(0,31,nop);
        printf("%d",h);
        for(auto *s:{&y,&x})printf(" %lld %lld %lld %lld",s->leaves,s->halves,s->locally,s->possible);
        puts("");
    }
}
'''
(w/"count.cpp").write_text(main)
cc=shutil.which("g++") or shutil.which("clang++")
assert cc
subprocess.run([cc,"-O3","-std=c++17",str(w/"count.cpp"),"-o",str(w/"count")],check=True)
with (w/"input").open() as f, (w/"counts").open("w") as out:
    subprocess.run([str(w/"count")],stdin=f,stdout=out,check=True,timeout=245)
import numpy as np
rows=np.loadtxt(w/"counts",dtype=np.int64)
for h in (10,11):
    t=rows[rows[:,0]==h,1:].reshape(-1,2,4)
    prod=t[:,0,-1]*t[:,1,-1]
    print("h",h,"side totals [unlabeled, degrees, local expansion, all edges individually possible]",
          t.sum(axis=(0,1)).tolist(),"classes with both sides",int((prod>0).sum()),
          "pairs ignoring F",int(prod.sum()),"max class",int(prod.max()),
          "max surviving half count",int(t[:,:,-1].max()))
```
