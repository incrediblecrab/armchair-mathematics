```python
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
from collections import Counter
import subprocess
import networkx as nx
import numpy as np

# At three consecutive blocks A|U|B, let X,Y be sets of types with
# every X-Y edge red (the same type on opposite sides is allowed).
# Write p=|A intersect X|, q=|B intersect Y|. Outside U we can build
# a red chain of length min(2*q,2*p+1) ending in B. Append an entire
# red clique in U intersect X. Also test the opposite orientation.
# Apply this at EVERY step of constructing each half of a 16|16 split;
# different steps must lie on one path through the multiset lattice.
cases=[]
for g in ("G`UkbC","J@JGirWwdE?"):
    G=nx.from_graph6_bytes(g.encode())
    m=len(G)
    A=nx.to_numpy_array(G,nodelist=range(m),dtype=np.int16)
    cs=list(nx.find_cliques(nx.complement(G)))
    if m==8:
        W=[(2,5,4,4,5,3,3,6),(2,5,4,5,5,3,3,5),(2,6,4,4,5,3,3,5)]
    else:
        ran=[(1,1),(1,4),(1,4),(1,6),(2,6),(5,6),(5,6),(1,6),(1,5),(1,1),(1,6)]
        W=np.array(list(product(*(range(a,b+1) for a,b in ran))),np.int16)
        W=W[W.sum(1)==32]
        D=W@A;H=(D==13).astype(np.int16)
        keep=(D.max(1)==13)&((W*D).sum(1)==388)&(((H@A)*H).sum(1)==0)
        for c in cs:keep &= W[:,c].sum(1)<=13
        aut=[list(f[i] for i in range(m)) for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
        W=sorted({min(tuple(w[p].tolist()) for p in aut) for w in W[keep]})
    for w in W:
        cases.append((g,w,[sum(1<<j for j in G[i]) for i in range(m)],
                      [sum(1<<j for j in c) for c in cs]))
assert len(cases)==124

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <vector>
using namespace std;
using clk=chrono::steady_clock;
using ar=array<int,11>;
struct Data{unsigned char n=0,e=0,r[11]={};short tail=0,pre=0,half=0;};
struct Rect{int X,Y;};
struct Test{int X,Y,q,pmax;vector<int> cx,cy;};
int m,nc,full,SIZE,adj[11],w[11],strd[11],cl[64];
vector<Data>d;vector<Rect>rects;
int M(int n){return n<=13?n*(n-1)/2:12*n-78;}
int sum(int mask,const ar&a){
    int z=0;while(mask){z+=a[__builtin_ctz((unsigned)mask)];mask&=mask-1;}return z;
}
ar unpack(int id){ar h{};for(int t=0;t<m;t++)h[t]=id/strd[t]%(1+w[t]);return h;}
int common(int x){
    int y=full;
    while(x){int t=__builtin_ctz((unsigned)x);x&=x-1;y&=~adj[t];}
    return y;
}
int side(int id,int cap,long long &nst,long long &ngood){
    ar h=unpack(id),other=unpack(SIZE-1-id),stride{},clip{};
    int sz=1,blue[11]={};
    for(int t=0;t<m;t++){
        stride[t]=sz;sz*=1+h[t];
        blue[t]=sum(adj[t],other);
        clip[t]=12-2*(16-blue[t]);
    }
    vector<Test> tests;
    for(auto rr:rects){
        int p=sum(rr.X,h),q=sum(rr.Y,other);
        if(!p||!q)continue;
        if(min(p,q)>=7)return 999;
        Test z{rr.X,rr.Y,q,p,{},{}};
        for(int k=0;k<nc;k++){
            int c=cl[k]&rr.X,b=cl[k]&rr.Y;
            if(c && sum(c,h)+min(2*q,2*p+1)>13)z.cx.push_back(c);
            if(b && sum(b,h)+min(2*p,2*q+1)>13)z.cy.push_back(b);
        }
        // Keep even when no clique extension is possible: the exterior
        // chain bounds the allowed inward rank at an individual endpoint.
        tests.push_back(z);
    }
    int offset=M(16)-2*d[id].e;
    vector<short> f(sz,999);f[0]=0;
    ar a{};int orig=0,k=0;
    for(int z=1;z<sz;z++){
        for(int t=0;t<m;t++){
            k++;orig+=strd[t];
            if(++a[t]<=h[t])break;
            k-=a[t];orig-=a[t]*strd[t];a[t]=0;
        }
        int possible=0;
        for(int t=0;t<m;t++)if(a[t] && f[z-stride[t]]!=999)possible|=1<<t;
        if(!possible)continue;
        ++nst;
        ar charge{};
        for(int t=0;t<m;t++)if(possible>>t&1){
            int r=d[orig].r[t];
            charge[t]=max({r-1,11-2*(16-k),clip[t]});
            if(f[z-stride[t]]+charge[t]+offset>cap)possible^=1<<t;
        }
        for(const auto&v:tests){
            if(!possible)break;
            int p=v.pmax-sum(v.X,a),q=v.q;
            int aend=min(2*p,2*q+1),bend=min(2*q,2*p+1);
            // U is the current inner suffix of the half, including the
            // proposed new outermost type. This test is order-independent.
            bool bad=false;
            for(int c:v.cx)if(sum(c,a)+bend>13){bad=true;break;}
            if(!bad)for(int c:v.cy)if(sum(c,a)+aend>13){bad=true;break;}
            if(bad){possible=0;break;}
            int ts=possible&v.X;
            // A chain ending at that particular type can use one more
            // X than lies in A. Remove its endpoint before concatenation.
            int before=min(2*p+1,2*q);
            while(ts){
                int t=__builtin_ctz((unsigned)ts);ts&=ts-1;
                if(d[orig].r[t]+before>13)possible^=1<<t;
            }
        }
        if(possible)++ngood;
        while(possible){
            int t=__builtin_ctz((unsigned)possible);possible&=possible-1;
            f[z]=min((int)f[z],f[z-stride[t]]+charge[t]);
        }
    }
    return f.back()==999?999:max((int)d[id].pre,offset+f.back());
}
int main(int argc,char**argv){
    cin>>m>>nc;SIZE=1;full=(1<<m)-1;
    for(int i=0;i<m;i++){cin>>w[i];strd[i]=SIZE;SIZE*=1+w[i];}
    for(int i=0;i<m;i++)cin>>adj[i];
    for(int i=0;i<nc;i++)cin>>cl[i];
    for(int x=1;x<=full;x++){
        int y=common(x);
        if(y && common(y)==x)rects.push_back({x,y});
    }
    ar a{};vector<int>half;
    d.resize(SIZE);
    for(int p=1;p<SIZE;p++){
        for(int t=0;t<m;t++){if(++a[t]<=w[t])break;a[t]=0;}
        auto&z=d[p];int n=0,t0=-1;
        for(int t=0;t<m;t++)if(a[t]){n+=a[t];t0=t;}
        z.n=n;if(n>16)continue;
        int e=d[p-strd[t0]].e+sum(full&~adj[t0],a)-1;z.e=e;
        int tail=999,halfval=999,pre=999;
        for(int t=0;t<m;t++)if(a[t]){
            auto &minus=d[p-strd[t]];
            int r=1;
            if(n>1){
                r=99;
                for(int u=0;u<m;u++)if(a[u]>(t==u)){
                    int val=d[p-strd[u]].r[t];
                    if(!(adj[t]>>u&1))val=max(val,1+(int)minus.r[u]);
                    r=min(r,val);
                }
            }
            z.r[t]=r;
            tail=min(tail,minus.tail+r-1);
            halfval=min(halfval,minus.half+max(r-1,11-2*(16-n)));
            pre=min(pre,(int)minus.pre);
        }
        z.tail=tail;z.half=halfval;z.pre=max(pre,M(n)-2*e+tail);
        if(n==16 && p<=SIZE-1-p)half.push_back(p);
    }
    int cuts=0,cheap=0,rect=0,first=0,both=0,mins=999;
    long long nst=0,ngood=0;
    auto stop=clk::now()+chrono::milliseconds(atoi(argv[1]));
    for(int p:half){
        if((cuts&127)==0 && clk::now()>stop)break;
        int q=SIZE-1-p;cuts++;
        int b[2]={max((int)d[p].pre,M(16)-2*d[p].e+d[p].half),
                  max((int)d[q].pre,M(16)-2*d[q].e+d[q].half)};
        if(b[0]+b[1]>8)continue;
        cheap++;
        auto h=unpack(p),j=unpack(q);
        bool fail=false;
        for(auto r:rects)if(sum(r.X,h)>=7 && sum(r.Y,j)>=7){fail=true;break;}
        if(fail)continue;
        rect++;
        int left=side(p,8-b[1],nst,ngood);
        if(left+b[1]>8)continue;
        first++;
        int right=side(q,8-left,nst,ngood);
        if(left+right<=8){both++;mins=min(mins,left+right);}
    }
    cout<<half.size()<<" "<<cuts<<" "<<cheap<<" "<<rect<<" "<<first<<" "<<both
        <<" "<<mins<<" "<<rects.size()<<" "<<nst<<" "<<ngood<<endl;
}
'''
with TemporaryDirectory(prefix="window194-") as tmp:
    path=Path(tmp);(path/"test.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"test.cpp"),"-o",str(path/"test")],check=True)
    t0=monotonic();done=[];dead=[];tot=Counter()
    for i in dict.fromkeys([104,0,1,2,3,72,123]+list(range(124))):
        if monotonic()-t0>249:break
        g,w,A,C=cases[i]
        t=monotonic()
        p=subprocess.run([str(path/"test"),"12500"],text=True,capture_output=True,check=True,
                         input=" ".join(map(str,[len(w),len(C),*w,*A,*C])))
        total,seen,ch,re,one,two,low,nrect,ns,ng=map(int,p.stdout.split())
        if seen==total:
            done.append(i)
            if two==0:dead.append(i)
        tot.update(dict(processed=seen,basic=ch,biclique=re,one=one,both=two))
        if len(done)<=12 or two==0 or seen!=total:
            print("case",i,"cuts",seen,"/",total,"survive charge, rectangle, one half, both halves",
                  (ch,re,one,two),"min charge",low,"red rectangles",nrect,
                  "lattice states visited/retained",ns,ng,"sec",round(monotonic()-t,2),flush=True)
    print("Fully covered",len(done),"of 124. Cumulative",dict(tot),"rigorous exclusions",dead,
          "incomplete",[i for i in range(124) if i not in done])
```
