```python
from itertools import product, combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import numpy as np
import networkx as nx

# All cut tests must support the SAME path through the full multiset DAG.
# Project supported paths back onto global transitions after each cut depth,
# intersect with reversal, and repeat. A partial sweep must not delete arcs.
G = nx.from_graph6_bytes(b"J@JGirWwdE?")
A = nx.to_numpy_array(G, nodelist=range(11), dtype=np.int16)
cl = list(nx.find_cliques(nx.complement(G)))
ranges = [(1,1),(1,4),(1,4),(1,6),(2,6),(5,6),(5,6),(1,6),(1,5),(1,1),(1,6)]
W = np.array(list(product(*(range(a,b+1) for a,b in ranges))),np.int16)
W = W[W.sum(1)==32]
D = W@A
H = (D==13).astype(np.int16)
ok = (D.max(1)==13)&((W*D).sum(1)==388)&(((H@A)*H).sum(1)==0)
for c in cl: ok &= W[:,c].sum(1)<=13
aut = [list(f[i] for i in range(11)) for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
W = sorted({min(tuple(w[p].tolist()) for p in aut) for w in W[ok]})
assert len(W)==121

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using clk=chrono::steady_clock;
using ar=array<int,11>;
using B=uint8_t;
using S=uint16_t;
const int INF=10000;
int m,K,all,st[11],A[11],w[11],nc,C[64],N[11],totalbudget;
bool allowed[14][14][14]={};
struct Z{array<B,11>a{},r{};B n=0;short e=0,tail=0,pre=0;S pos=0,live=0;};
vector<Z>d;
vector<int>lev[33];
vector<pair<int,int>>rect;
int M(int n){int u=min(n,K);return u*(u-1)/2+(n-u)*(K-1);}
int wt(int mask,int p){int z=0;while(mask){z+=d[p].a[__builtin_ctz((unsigned)mask)];mask&=mask-1;}return z;}
int common(int x){int y=(1<<m)-1;while(x){y&=~A[__builtin_ctz((unsigned)x)];x&=x-1;}return y;}
bool reach(){
    vector<B>f(all+1),b(all+1);
    f[0]=1;b[all]=1;
    for(int p=0;p<all;p++)if(f[p])for(int ts=d[p].live;ts;ts&=ts-1)
        f[p+st[__builtin_ctz((unsigned)ts)]]=1;
    if(!f[all])return false;
    for(int p=all-1;p>=0;p--){
        if(!f[p]){d[p].live=0;continue;}
        for(int ts=d[p].live;ts;ts&=ts-1){
            int t=__builtin_ctz((unsigned)ts);
            if(b[p+st[t]])b[p]=1;else d[p].live^=1<<t;
        }
    }
    return true;
}
void init(){
    int n=1;for(int t=0;t<m;t++){st[t]=n;n*=w[t]+1;}
    all=n-1;d.resize(n);
    for(int x=1;x<(1<<m);x++){int y=common(x);if(y&&common(y)==x)rect.emplace_back(x,y);}
    for(int g=0;g<14;g++)for(int s=0;s<8192;s++){
        bool hit[2]={};
        for(int o=0;o<2;o++){
            int last=-1;
            for(int j=0;j<14;j++){
                int v=j%2?13-j/2:j/2;if(o)v=13-v;
                if(last>=0&&(last==g||v==g)){
                    int u=last==g?v:last;hit[o]|=(s>>(u-(u>g)))&1;
                }last=v;
            }
        }
        if(hit[0]&&hit[1])allowed[g][__builtin_popcount((unsigned)s)]
            [__builtin_popcount((unsigned)(s&((1<<g)-1)))]=1;
    }
    ar a{};
    for(int p=0;p<n;p++){
        if(p)for(int t=0;t<m;t++){if(++a[t]<=w[t])break;a[t]=0;}
        auto&z=d[p];int t0=0;
        for(int t=0;t<m;t++){
            z.a[t]=a[t];z.n+=a[t];
            if(a[t]){z.pos|=1<<t;t0=t;}
            if(a[t]<w[t])z.live|=1<<t;
        }
        lev[z.n].push_back(p);
        if(!p)continue;
        z.e=d[p-st[t0]].e+z.n-wt(A[t0],p)-1;
        int tail=INF,pre=INF;
        for(int ts=z.pos;ts;ts&=ts-1){
            int t=__builtin_ctz((unsigned)ts),q=p-st[t],r=z.n==1?1:64;
            for(int us=d[q].pos;us;us&=us-1){
                int u=__builtin_ctz((unsigned)us),v=d[p-st[u]].r[t];
                if(!(A[t]>>u&1))v=max(v,1+d[q].r[u]);r=min(r,v);
            }
            z.r[t]=r;tail=min(tail,d[q].tail+r-1);pre=min(pre,(int)d[q].pre);
        }
        z.tail=tail;z.pre=max(pre,M(z.n)-2*z.e+tail);
    }
    totalbudget=2*(M(32)-d[all].e);
    for(int p=0;p<all;p++){
        auto&z=d[p];
        if(z.pre+d[all-p].pre>totalbudget){z.live=0;continue;}
        for(int ts=z.live;ts;ts&=ts-1){
            int t=__builtin_ctz((unsigned)ts);
            for(int j=0;j<nc;j++)if(K==13&&wt(C[j],all)==13&&!(C[j]>>t&1)){
                int b=C[j]&A[t];
                if(!allowed[wt(C[j],p)][wt(b,all)][wt(b,p)]){
                    z.live^=1<<t;break;
                }
            }
        }
    }
}
long long arcs(){long long a=0;for(auto&z:d)a+=__builtin_popcount((unsigned)z.live);return a;}
struct Side{
    int id,other,n,k,off,lb,base;
    ar step{},clip{};
    vector<int>g;
    vector<S>mask;
    vector<short>f,b;
    struct Test{int x,y,q;vector<int>cx,cy;};
    Side(int p):id(p),other(all-p),n(1),k(d[p].n){
        for(int t=0;t<m;t++){
            step[t]=n;n*=1+d[p].a[t];
            clip[t]=K-1-2*(32-k-wt(A[t],other));
        }
        off=M(k)-2*d[id].e;
        base=max(0,d[id].pre-off);
        g.resize(n);mask.resize(n);f.assign(n,INF);b.assign(n,INF);
    }
    int cost(int s,int t)const{
        int q=g[s];return max({d[id-q].r[t]-1,K-2-2*d[q].n,clip[t]});
    }
    int forward(int limit){
        if(base>limit)return INF;
        vector<Test>T;
        for(auto [x,y]:rect){
            int p=wt(x,id),q=wt(y,other);if(!p||!q)continue;
            if(2*min(p,q)>K)return INF;
            Test u{x,y,q,{},{}};
            for(int j=0;j<nc;j++){
                int a=C[j]&x,b=C[j]&y;
                if(wt(a,id)+min(2*q,2*p+1)>K)u.cx.push_back(a);
                if(wt(b,id)+min(2*p,2*q+1)>K)u.cy.push_back(b);
            }
            T.push_back(u);
        }
        f[0]=0;ar a{};int orig=0;
        for(int s=0;s<n;s++){
            if(s)for(int t=0;t<m;t++){
                orig+=st[t];if(++a[t]<=d[id].a[t])break;
                orig-=a[t]*st[t];a[t]=0;
            }
            g[s]=orig;
            if(f[s]>limit||s==n-1)continue;
            int rem=id-orig,ts=d[orig].live&d[rem].pos;
            if(!ts)continue;
            for(auto&u:T){
                int p=wt(u.x,orig),l=min(2*u.q,2*p+1),r=min(2*p,2*u.q+1);
                for(int c:u.cx)if(l+wt(c,rem)>K){ts=0;break;}
                for(int c:u.cy)if(r+wt(c,rem)>K){ts=0;break;}
                for(int xs=u.x&ts;xs;xs&=xs-1){
                    int t=__builtin_ctz((unsigned)xs);
                    if(l+d[rem].r[t]>K)ts^=1<<t;
                }
                if(!ts)break;
            }
            mask[s]=ts;
            for(;ts;ts&=ts-1){int t=__builtin_ctz((unsigned)ts),v=s+step[t];
                f[v]=min((int)f[v],f[s]+cost(s,t));
            }
        }
        return max(base,(int)f.back());
    }
    void mark(int limit,vector<S>&used,bool reverse){
        b.back()=0;
        for(int s=n-2;s>=0;s--)for(int ts=mask[s];ts;ts&=ts-1){
            int t=__builtin_ctz((unsigned)ts),v=s+step[t],c=cost(s,t)+b[v];
            b[s]=min((int)b[s],c);
            if(f[s]+c<=limit)used[reverse?all-g[s]-st[t]:g[s]]|=1<<t;
        }
    }
};
clk::time_point deadline;
// Precompute a half-cost lower bound for each target depth before the
// expensive support pass. Recurrence removes the outermost vertex.
vector<short> cheap(int k){
    vector<short>f(all+1);
    for(int n=1;n<=k;n++)for(int p:lev[n]){
        int b=INF;for(int ts=d[p].pos;ts;ts&=ts-1){
            int t=__builtin_ctz((unsigned)ts);
            b=min(b,f[p-st[t]]+max(d[p].r[t]-1,K-2-2*(k-n)));
        }
        f[p]=b;
    }
    return f;
}
int sweep(int k){
    auto f=cheap(k),g=k==16?f:cheap(32-k);vector<S>used(all+1);
    long long before=arcs();int pre=0,examined=0,surv=0;
    for(int p:lev[k]){
        if(k==16&&p>all-p)continue;
        if(!d[p].live)continue;
        if(clk::now()>deadline){
            cout<<"unfinished k="<<k<<" examined="<<examined<<" survivors="<<surv<<endl;return -1;
        }
        int q=all-p,budget=32*(K-1)-2*(d[all].e-d[p].e-d[q].e);
        int l0=max((int)f[p],d[p].pre+2*d[p].e-M(k));
        int r0=max((int)g[q],d[q].pre+2*d[q].e-M(32-k));
        if(l0+r0>budget)continue;
        pre++;examined++;
        Side L(p);int l=L.forward(budget-r0);if(l+r0>budget)continue;
        Side R(q);int r=R.forward(budget-l);if(l+r>budget)continue;
        surv++;
        L.mark(budget-r,used,false);R.mark(budget-l,used,k!=16);
    }
    if(!surv){cout<<"k="<<k<<" eligible="<<pre<<" survivors=0"<<endl;return 0;}
    for(int p=0;p<all;p++)for(int ts=d[p].live;ts;ts&=ts-1){
        int t=__builtin_ctz((unsigned)ts),q=all-p-st[t];
        bool ok=(k==16?(used[p]|used[q]):(used[p]&used[q]))>>t&1;
        if(!ok)d[p].live^=1<<t;
    }
    if(!reach())return 0;
    auto after=arcs();cout<<"k="<<k<<" eligible="<<pre<<" survivors="<<surv<<" arcs="
                          <<before<<"->"<<after<<endl;
    return after==before?1:2;
}
int main(int argc,char**argv){
    K=atoi(argv[1]);cin>>m>>nc;for(int i=0;i<m;i++)cin>>w[i];
    for(int i=0;i<m;i++)cin>>A[i];for(int i=0;i<nc;i++)cin>>C[i];
    init();
    vector<int>control;int fixed=atoi(argv[3]);
    if(fixed){
        vector<S>u(all+1);vector<int>v(32);for(int&t:v)cin>>t;
        for(int o=0;o<2;o++){int p=0;for(int t:v){u[p]|=1<<t;p+=st[t];}reverse(v.begin(),v.end());}
        for(int p=0;p<all;p++)d[p].live&=u[p];
    }
    if(!reach()){cout<<"UNSAT initial"<<endl;return 0;}
    deadline=clk::now()+chrono::milliseconds(atoi(argv[2]));
    vector<int>ks={16,13,15,12,14,11,10};
    for(int rep=0;rep<4;rep++){
        bool change=false;
        for(int k:ks){
            int r=sweep(k);if(r<1){cout<<(r==0?"UNSAT":"OPEN time")<<endl;return 0;}
            change|=r==2;
        }
        if(!change)break;
    }
    cout<<"OPEN propagated arcs "<<arcs()<<endl;
}
'''
def run(exe,w,cap,sec,fixed=()):
    adj=[sum(1<<j for j in G[i]) for i in range(11)]
    C=[sum(1<<t for t in c) for c in cl]
    res=subprocess.run([str(exe),str(cap),str(int(sec*1000)),str(int(bool(fixed)))],
                       input=" ".join(map(str,[11,len(C),*w,*adj,*C,*fixed])),
                       text=True,capture_output=True,check=True,timeout=sec+20)
    print("weights",w,"cap",cap,res.stdout.strip(),sep="\n",flush=True)
    return res.stdout.splitlines()[-1]
with TemporaryDirectory(prefix="cutsweep194-") as tmp:
    path=Path(tmp);(path/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    near=[4,0,4,6,1,6,4,6,1,6,3,3,6,3,4,10,3,9,7,10,10,7,5,7,5,7,5,7,5,2,8,5]
    assert run(path/"s",W[104-3],14,12,near).startswith("OPEN")
    start=monotonic();closed=[]
    for i in dict.fromkeys([3,104,4,5,85,123]+list(range(3,124))):
        rem=247-(monotonic()-start)
        if rem<3:break
        state=run(path/"s",W[i-3],13,min(rem,36))
        if state.startswith("UNSAT"):closed.append(i)
    print("New whole-graph exclusions:",closed)
```
