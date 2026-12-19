```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import networkx as nx

# Close the nine unexhausted cuts from turn 11. Strengthen path consistency
# by accounting for every crossing red edge separately on each side of
# EVERY vertical and horizontal seam of the crossing-rank grid.
src = r'''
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
const int INF=10000,NA=80;
int m,K,all,A[11],w[11],st[11],nc,C[64],budget;
int gap[14][14][14]={};
vector<array<B,11>> lowerR;
bool red(int t,int u){return !(A[t]>>u&1);}
int sum(int set,const ar&a){
    int z=0;while(set){int t=__builtin_ctz((unsigned)set);set&=set-1;z+=a[t];}return z;
}
ar dec(int p){ar a{};for(int t=0;t<m;t++)a[t]=p/st[t]%(1+w[t]);return a;}
void init(){
    int n=1;for(int t=0;t<m;t++){st[t]=n;n*=w[t]+1;}
    all=n-1;lowerR.resize(n);
    ar a{};
    for(int p=1;p<n;p++){
        for(int t=0;t<m;t++){if(++a[t]<=w[t])break;a[t]=0;}
        for(int t=0;t<m;t++)if(a[t]){
            int b=NA;
            for(int u=0;u<m;u++)if(a[u]>(t==u)){
                int z=lowerR[p-st[u]][t];
                if(red(t,u))z=max(z,1+lowerR[p-st[t]][u]);
                b=min(b,z);
            }
            lowerR[p][t]=b==NA?1:b;
        }
    }
    for(int k=0;k<14;k++)for(int s=0;s<8192;s++){
        bool hit[2]={};
        for(int o=0;o<2;o++){
            int last=-1;
            for(int j=0;j<14;j++){
                int v=j%2?13-j/2:j/2;if(o)v=13-v;
                if(last>=0 && (last==k||v==k)){
                    int u=last==k?v:last;
                    hit[o]|=(s>>(u-(u>k)))&1;
                }
                last=v;
            }
        }
        if(hit[0]&&hit[1])gap[k][__builtin_popcount((unsigned)s)]
            [__builtin_popcount((unsigned)(s&((1<<k)-1)))]=1;
    }
}
struct E{int a,b,t,c,raw;};
struct D{
    ar h{};
    int n;
    vector<int>lv,gid,ff,bb;
    vector<ar>cnt;
    vector<E>e;
    vector<vector<int>>in,out;
    vector<B>on;
    void index(){
        in.assign(n,{});out.assign(n,{});
        for(int i=0;i<(int)e.size();i++){out[e[i].a].push_back(i);in[e[i].b].push_back(i);}
        on.assign(e.size(),1);
    }
    void build(int id,const vector<int>&fixed){
        h=dec(id);ar other=dec(all-id),step{};n=1;
        for(int t=0;t<m;t++){step[t]=n;n*=h[t]+1;}
        lv.resize(n);gid.resize(n);cnt.resize(n);
        for(int s=0;s<n;s++){
            auto&a=cnt[s];
            for(int t=0;t<m;t++){
                a[t]=s/step[t]%(1+h[t]);lv[s]+=a[t];gid[s]+=a[t]*st[t];
            }
            for(int t=0;t<m;t++)if(a[t]<h[t]&&(fixed.empty()||t==fixed[lv[s]])){
                bool ok=true;
                if(K==13)for(int j=0;j<nc;j++)if(!(C[j]>>t&1)){
                    int k=sum(C[j],a),b=0;
                    for(int u=0;u<m;u++)if((C[j]&A[t])>>u&1)b+=w[u];
                    if(!gap[k][b][sum(C[j]&A[t],a)]){ok=false;break;}
                }
                if(!ok)continue;
                int raw=max(int(lowerR[id-gid[s]][t])-1,K-2-2*lv[s]);
                int deg=16-sum(A[t],other);
                e.push_back({s,s+step[t],t,max(raw,K-1-2*deg),raw});
            }
        }
        index();
    }
    int shortest(){
        ff.assign(n,INF);bb.assign(n,INF);ff.front()=bb.back()=0;
        for(int s=0;s<n;s++)if(ff[s]<INF)
            for(int i:out[s])if(on[i]){auto z=e[i];ff[z.b]=min(ff[z.b],ff[s]+z.c);}
        for(int s=n-1;s>=0;s--)for(int i:out[s])if(on[i]){
            auto z=e[i];bb[s]=min(bb[s],bb[z.b]+z.c);
        }
        return ff.back();
    }
    int via(int i)const{auto z=e[i];return ff[z.a]+z.c+bb[z.b];}
    vector<int> shrink(){
        vector<int>ids,map(n,-1),l,g;vector<ar>a;
        for(int i=0;i<(int)e.size();i++)if(on[i]){
            ids.push_back(i);map[e[i].a]=map[e[i].b]=0;
        }
        assert(map.front()==0&&map.back()==0);
        for(int s=0;s<n;s++)if(map[s]==0){
            map[s]=l.size();l.push_back(lv[s]);g.push_back(gid[s]);a.push_back(cnt[s]);
        }
        vector<E>v;for(int i:ids){auto z=e[i];z.a=map[z.a];z.b=map[z.b];v.push_back(z);}
        lv.swap(l);gid.swap(g);cnt.swap(a);e.swap(v);n=lv.size();index();return ids;
    }
    vector<int> tails(){
        int ne=e.size();
        vector<int>r(ne);
        for(int i=0;i<ne;i++)r[i]=lowerR[gid.back()-gid[e[i].a]][e[i].t];
        if((long long)ne*n>2300000)return r;
        vector<B>H((long long)ne*n,NA),J((long long)ne*n,NA);
        for(int s=n-1;s>=0;s--)for(int t=s+1;t<n;t++)if(lv[t]>lv[s]){
            for(int i:out[s]){
                auto u=e[i];int z=NA;
                if(u.b==t)z=1;
                else if(lv[t]>lv[s]+1)for(int j:in[t]){
                    auto v=e[j];int h=H[(long long)i*n+v.a];
                    if(red(u.t,v.t))h=max(h,1+J[(long long)j*n+u.b]);
                    z=min(z,h);
                }
                H[(long long)i*n+t]=z;
            }
            for(int j:in[t]){
                auto v=e[j];int z=NA;
                if(v.a==s)z=1;
                else if(lv[t]>lv[s]+1)for(int i:out[s]){
                    auto u=e[i];int h=J[(long long)j*n+u.b];
                    if(red(u.t,v.t))h=max(h,1+H[(long long)i*n+v.a]);
                    z=min(z,h);
                }
                J[(long long)j*n+s]=z;
            }
        }
        for(int i=0;i<ne;i++)r[i]=max(r[i],(int)H[(long long)i*n+n-1]);
        return r;
    }
};
long long seamDrops=0,nodes=0,rounds=0,leaves=0;
clk::time_point deadline;
vector<int>witness;
struct Pair{
    D x,y;vector<B>ok;
    bool compact(){
        int a=x.shortest(),b=y.shortest();if(a+b>budget)return false;
        int ny=y.e.size();
        for(int i=0;i<(int)x.e.size();i++)if(x.via(i)+b>budget)x.on[i]=0;
        for(int j=0;j<ny;j++)if(y.via(j)+a>budget)y.on[j]=0;
        auto I=x.shrink(),J=y.shrink();
        if(!ok.empty()){
            vector<B>sub((long long)I.size()*J.size());
            for(int i=0;i<(int)I.size();i++)for(int j=0;j<(int)J.size();j++)
                sub[(long long)i*J.size()+j]=ok[(long long)I[i]*ny+J[j]];
            sub.swap(ok);
        }
        return true;
    }
    void dp(bool inward,vector<B>&X,vector<B>&Y,const vector<int>&h,const vector<int>&k){
        int ny=y.e.size();
        X.assign((long long)x.e.size()*y.n,NA);Y.assign((long long)ny*x.n,NA);
        for(int ii=0;ii<x.n;ii++){
            int s=inward?x.n-1-ii:ii;
            for(int jj=0;jj<y.n;jj++){
                int t=inward?y.n-1-jj:jj;
                auto&floor=lowerR[all-x.gid[s]-y.gid[t]];
                for(int i:x.out[s])if(x.on[i]){
                    auto e=x.e[i];int z=NA;
                    if(inward?t==y.n-1:t==0)z=inward?h[i]:1;
                    else for(int j:(inward?y.out[t]:y.in[t]))if(y.on[j]&&ok[(long long)i*ny+j]){
                        auto f=y.e[j];int a=X[(long long)i*y.n+(inward?f.b:f.a)];
                        if(red(e.t,f.t))a=max(a,1+Y[(long long)j*x.n+(inward?e.b:e.a)]);
                        z=min(z,a);
                    }
                    X[(long long)i*y.n+t]=inward?max(z,(int)floor[e.t]):z;
                }
                for(int j:y.out[t])if(y.on[j]){
                    auto f=y.e[j];int z=NA;
                    if(inward?s==x.n-1:s==0)z=inward?k[j]:1;
                    else for(int i:(inward?x.out[s]:x.in[s]))if(x.on[i]&&ok[(long long)i*ny+j]){
                        auto e=x.e[i];int a=Y[(long long)j*x.n+(inward?e.b:e.a)];
                        if(red(e.t,f.t))a=max(a,1+X[(long long)i*y.n+(inward?f.b:f.a)]);
                        z=min(z,a);
                    }
                    Y[(long long)j*x.n+s]=inward?max(z,(int)floor[f.t]):z;
                }
            }
        }
    }
    int seams(D&a,D&b,const vector<B>&P,const vector<B>&R,bool tr){
        int na=a.e.size(),ny=y.e.size(),changes=0;
        b.shortest();
        vector<int>cost(na),f(a.n),g(a.n);
        auto at=[&](int i,int j)->B&{return ok[tr?(long long)j*ny+i:(long long)i*ny+j];};
        for(int t=1;t<b.n-1;t++){
            for(int outer=0;outer<2;outer++){
                ar block=b.cnt[t];
                if(!outer)for(int k=0;k<m;k++)block[k]=b.h[k]-block[k];
                int ncol=outer?b.lv[t]:16-b.lv[t],edges=0;ar deg{};
                for(int k=0;k<m;k++){deg[k]=ncol-sum(A[k],block);edges+=a.h[k]*deg[k];}
                int cap=(K-1)*(16+ncol)-2*edges;
                int bc=outer?b.ff[t]:b.bb[t];
                fill(f.begin(),f.end(),INF);f[0]=0;
                for(int s=0;s<a.n;s++)for(int i:a.out[s])if(a.on[i]){
                    auto u=a.e[i];
                    int p=outer?max((int)R[(long long)i*b.n+t]-1,K-2-2*a.lv[s])
                               :u.raw+(int)P[(long long)i*b.n+t]-1;
                    cost[i]=max(p,K-1-2*deg[u.t]);
                    f[u.b]=min(f[u.b],f[s]+cost[i]);
                }
                if(f.back()+bc>cap){
                    for(int j:b.in[t])if(b.on[j]){b.on[j]=0;changes++;}
                    for(int j:b.out[t])if(b.on[j]){b.on[j]=0;changes++;}
                    break;
                }
                fill(g.begin(),g.end(),INF);g.back()=0;
                for(int s=a.n-1;s>=0;s--)for(int i:a.out[s])if(a.on[i]){
                    auto u=a.e[i];g[s]=min(g[s],cost[i]+g[u.b]);
                }
                for(int j:(outer?b.in[t]:b.out[t]))if(b.on[j]){
                    auto z=b.e[j];
                    int rem=cap-z.c-(outer?b.ff[z.a]:b.bb[z.b]);
                    for(int i=0;i<na;i++)if(a.on[i]&&at(i,j)){
                        auto u=a.e[i];
                        if(f[u.a]+cost[i]+g[u.b]>rem){at(i,j)=0;changes++;}
                    }
                }
            }
        }
        seamDrops+=changes;return changes;
    }
    int support(D&a,D&b,bool tr){
        int ny=y.e.size(),ch=0;a.shortest();
        vector<int>f(b.n),g(b.n);
        for(int i=0;i<(int)a.e.size();i++)if(a.on[i]){
            auto at=[&](int j)->B&{return ok[tr?(long long)j*ny+i:(long long)i*ny+j];};
            int lim=budget-a.via(i);
            fill(f.begin(),f.end(),INF);f[0]=0;
            for(int s=0;s<b.n;s++)if(f[s]<=lim)for(int j:b.out[s])if(b.on[j]&&at(j)){
                auto z=b.e[j];f[z.b]=min(f[z.b],f[s]+z.c);
            }
            if(f.back()>lim){a.on[i]=0;ch++;continue;}
            fill(g.begin(),g.end(),INF);g.back()=0;
            for(int s=b.n-1;s>=0;s--)for(int j:b.out[s])if(b.on[j]&&at(j)){
                auto z=b.e[j];g[s]=min(g[s],z.c+g[z.b]);
                if(f[s]+z.c+g[z.b]>lim){at(j)=0;ch++;}
            }
        }
        return ch;
    }
    int tighten(){
        auto h=x.tails(),k=y.tails();
        for(int o=0;o<2;o++){
            D&a=o?y:x;auto&r=o?k:h;
            for(int i=0;i<(int)a.e.size();i++){
                if(r[i]>K)a.on[i]=0;
                a.e[i].raw=max(a.e[i].raw,r[i]-1);
                a.e[i].c=max(a.e[i].c,a.e[i].raw);
            }
        }
        if(x.shortest()+y.shortest()>budget)return -1;
        long long pairs=(long long)x.e.size()*y.e.size();
        if(pairs>9000000)return 0;
        if(ok.empty())ok.assign(pairs,1);
        vector<B>P,Q,R,S;dp(false,P,Q,h,k);dp(true,R,S,h,k);
        int ny=y.e.size(),ch=0;
        for(int i=0;i<(int)x.e.size();i++)if(x.on[i]){
            auto e=x.e[i];
            for(int j=0;j<ny;j++)if(y.on[j]&&ok[(long long)i*ny+j]){
                auto f=y.e[j];
                int p=P[(long long)i*y.n+f.a],q=Q[(long long)j*x.n+e.a],
                    r=R[(long long)i*y.n+f.b],s=S[(long long)j*x.n+e.b];
                if(max(p+r,q+s)>K+1||(red(e.t,f.t)&&max(p+s,q+r)>K)){
                    ok[(long long)i*ny+j]=0;ch++;
                }
            }
        }
        ch+=seams(x,y,P,R,false);ch+=seams(y,x,Q,S,true);
        ch+=support(x,y,false);ch+=support(y,x,true);
        return ch;
    }
};
int maxrank(const vector<int>&v){
    int L[32],R[32],z=1;
    for(int j=0;j<32;j++){L[j]=R[j]=1;
        for(int i=j-1;i>=0;i--){
            int x=R[i],y=L[i+1];bool a=red(v[i],v[j]);
            L[i]=a?max(y,1+x):y;R[i]=a?max(x,1+y):x;z=max({z,L[i],R[i]});
        }
    }return z;
}
int dfs(Pair&p){
    nodes++;
    while(true){
        if(clk::now()>deadline)return -1;
        if(!p.compact())return 0;
        rounds++;int c=p.tighten();if(c<0)return 0;if(!c)break;
    }
    vector<int>pick;bool side=false;
    for(int o=0;o<2;o++){
        auto&a=o?p.y:p.x;vector<vector<int>>z(16);
        for(int i=0;i<(int)a.e.size();i++)if(a.on[i])z[a.lv[a.e[i].a]].push_back(i);
        for(auto&v:z)if(v.empty())return 0;
        else if(v.size()>1&&(pick.empty()||v.size()<pick.size())){pick=v;side=o;}
    }
    if(pick.empty()){
        leaves++;vector<int>v(32);
        for(int o=0;o<2;o++){
            auto&a=o?p.y:p.x;
            for(int i=0;i<(int)a.e.size();i++)if(a.on[i]){
                auto u=a.e[i];v[o?31-a.lv[u.a]:a.lv[u.a]]=u.t;
            }
        }
        if(maxrank(v)<=K){witness=v;return 1;}return 0;
    }
    // Binary split, so each child preserves information shared by
    // many still-possible transitions at this depth.
    for(int b=0;b<2;b++){
        Pair q=p;auto&a=side?q.y:q.x;
        for(int j=0;j<(int)pick.size();j++)if((j<(int)pick.size()/2)==b)a.on[pick[j]]=0;
        int r=dfs(q);if(r)return r;
    }return 0;
}
int main(int argc,char**argv){
    K=atoi(argv[1]);int ms=atoi(argv[2]),fix=atoi(argv[3]),id=atoi(argv[4]);
    cin>>m>>nc;for(int i=0;i<m;i++)cin>>w[i];for(int i=0;i<m;i++)cin>>A[i];
    for(int i=0;i<nc;i++)cin>>C[i];
    init();vector<int>a,b;
    if(fix){a.resize(16);b.resize(16);for(int&t:a)cin>>t;for(int&t:b)cin>>t;
        reverse(b.begin(),b.end());id=0;for(int t:a)id+=st[t];}
    Pair z;z.x.build(id,(fix&1)?a:vector<int>());z.y.build(all-id,(fix&2)?b:vector<int>());
    int ec=0;for(int t=0;t<m;t++)ec+=z.x.h[t]*(16-sum(A[t],z.y.h));
    budget=32*(K-1)-2*ec;
    deadline=clk::now()+chrono::milliseconds(ms);
    int r=dfs(z);
    cout<<(r==1?"SAT":r==0?"UNSAT":"OPEN")<<" nodes "<<nodes<<" rounds "<<rounds
        <<" seam reductions "<<seamDrops<<" leaves "<<leaves<<endl;
    if(r==1){for(int t:witness)cout<<t<<" ";cout<<endl;}
}
'''
def run(exe,g,w,cap,seconds,split=0,fix=0,word=()):
    G=nx.from_graph6_bytes(g.encode())
    A=[sum(1<<j for j in G[i]) for i in range(len(G))]
    C=[sum(1<<t for t in c) for c in nx.find_cliques(nx.complement(G))
       if sum(w[t] for t in c)==13]
    data=[len(w),len(C),*w,*A,*C,*word]
    p=subprocess.run([str(exe),str(cap),str(int(seconds*1000)),str(fix),str(split)],
                     input=" ".join(map(str,data)),text=True,capture_output=True,
                     check=True,timeout=seconds+24)
    lines=p.stdout.splitlines()
    print("profile",w,"split",split,"cap",cap,"fixed",fix,lines[0],flush=True)
    if lines[0].startswith("SAT"):
        v=list(map(int,lines[1].split()))
        assert len(v)==32 and tuple(v.count(t) for t in range(len(w)))==tuple(w)
        if not fix:
            stride=1;idx=0
            for t,wt in enumerate(w):
                idx+=v[:16].count(t)*stride;stride*=wt+1
            assert idx==split
        blue=lambda i,j:(A[v[i]]>>v[j])&1
        L,R={},{}
        for j in range(32):
            L[j,j]=R[j,j]=1
            for i in reversed(range(j)):
                x,y=R[i,j-1],L[i+1,j]
                L[i,j],R[i,j]=(y,x) if blue(i,j) else (max(y,x+1),max(x,y+1))
        ranks=max(L.values()),max(R.values())
        assert max(ranks)<=cap
        mask=sum(blue(i,j)<<k for k,(i,j) in enumerate(combinations(range(32),2)))
        tri=sum(blue(i,j)&blue(i,k)&blue(j,k) for i,j,k in combinations(range(32),3))
        assert tri==0 and mask.bit_count()==194
        if cap==13:
            print("COUNTEREXAMPLE:",hex(mask),"ranks",ranks,"blue triangles",tri,"of 4960",
                  "ordered types",v,flush=True)
    return lines[0].split()[0]

with TemporaryDirectory(prefix="seams194-") as tmp:
    path=Path(tmp);(path/"test.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"test.cpp"),"-o",str(path/"test")],check=True)
    near=[4,0,4,6,1,6,4,6,1,6,3,3,6,3,4,10,3,9,7,10,10,7,5,7,5,7,5,7,5,2,8,5]
    assert run(path/"test","J@JGirWwdE?",[near.count(t) for t in range(11)],
               14,10,fix=3,word=near)=="SAT"
    # Check all seam inequalities on actual words, including non-avoiders at
    # their attained cap. Random cuts exercise blue and red cells in both signs.
    import random
    rng=random.Random(194)
    w0=(2,5,4,4,5,3,3,6);w1=(2,5,4,5,5,3,3,5)
    G=nx.from_graph6_bytes(b"G`UkbC")
    for trial in range(5):
        word=[t for t,wt in enumerate(w0) for _ in range(wt)];rng.shuffle(word)
        l=[1]*32;r=[1]*32;cap=1
        for j in range(32):
            l[j]=r[j]=1
            for i in reversed(range(j)):
                x,y=r[i],l[i+1]
                l[i],r[i]=(y,x) if G.has_edge(word[i],word[j]) else (max(y,1+x),max(x,1+y))
                cap=max(cap,l[i],r[i])
        assert run(path/"test","G`UkbC",w0,cap,5,fix=3,word=word)=="SAT"
    tasks=[(w0,i) for i in (70522,81681,82416,116331)]+[
           (w1,i) for i in (46221,47136,48849,97971,139710)]
    start=monotonic();undone=[];closed=[]
    for j,(w,i) in enumerate(tasks):
        sec=max(1,(247-(monotonic()-start))/(len(tasks)-j))
        status=run(path/"test","G`UkbC",w,13,min(sec,48),split=i)
        if status=="SAT":break
        (closed if status=="UNSAT" else undone).append((w,i))
    print("Newly exhausted cuts:",closed,"still open:",undone,flush=True)
```
