```python
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
from time import monotonic
import subprocess
import networkx as nx

# Whole-graph search for the three 8-type quotients. Before forming the
# Cartesian product of the two order DAGs, remove transitions incompatible
# with a red rectangle and an inward clique, or with the port budget.
# Use the unordered endpoint-rank bound for the ENTIRE remaining interval
# as a floor at every cell of the product. No projection is fixed.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using B=uint8_t;
using ar=array<int,11>;
using clk=chrono::steady_clock;
const int INF=10000,NA=70;
int m,K,all,nc,adj[11],w[11],st[11],cl[64],budget;
int M(int n){int a=min(n,K);return a*(a-1)/2+(n-a)*(K-1);}
bool red(int i,int j){return !(adj[i]>>j&1);}
int sum(int mask,const ar&a){int v=0;while(mask){v+=a[__builtin_ctz((unsigned)mask)];mask&=mask-1;}return v;}
struct Data{B r[11]={};short e=0,tail=0,pre=0,h=0;};
vector<Data>d;
vector<int>half;
vector<pair<int,int>>rect;
ar dec(int p){ar a{};for(int t=0;t<m;t++)a[t]=p/st[t]%(1+w[t]);return a;}
int common(int x){int y=(1<<m)-1;while(x){y&=~adj[__builtin_ctz((unsigned)x)];x&=x-1;}return y;}
void init(){
    int n=1;for(int t=0;t<m;t++){st[t]=n;n*=w[t]+1;}
    all=n-1;d.resize(n);
    for(int x=1;x<(1<<m);x++){int y=common(x);if(y&&common(y)==x)rect.emplace_back(x,y);}
    ar a{};
    for(int p=1;p<n;p++){
        for(int t=0;t<m;t++){if(++a[t]<=w[t])break;a[t]=0;}
        auto&z=d[p];int sz=0,t0=0;
        for(int t=0;t<m;t++)if(a[t]){sz+=a[t];t0=t;}
        z.e=d[p-st[t0]].e+sum(((1<<m)-1)&~adj[t0],a)-1;
        int tail=INF,h=INF,f=INF;
        for(int t=0;t<m;t++)if(a[t]){
            auto &minus=d[p-st[t]];int v=(sz==1?1:NA);
            for(int u=0;u<m;u++)if(a[u]>(t==u)){
                int l=d[p-st[u]].r[t];
                if(red(t,u))l=max(l,1+minus.r[u]);
                v=min(v,l);
            }
            z.r[t]=v;
            if(sz<=16){
                tail=min(tail,minus.tail+v-1);
                h=min(h,minus.h+max(v-1,K-2-2*(16-sz)));
                f=min(f,(int)minus.pre);
            }
        }
        if(sz<=16){z.tail=tail;z.h=h;z.pre=max(f,M(sz)-2*z.e+tail);}
        if(sz==16&&p<=all-p)half.push_back(p);
    }
}
struct E{int a,b,t,c;};
struct D{
    int n;
    vector<int>lev,gid,ff,bb;
    vector<E>e;
    vector<vector<int>>out,in;
    vector<B>on;
    void index(){
        out.assign(n,{});in.assign(n,{});
        for(int i=0;i<(int)e.size();i++){out[e[i].a].push_back(i);in[e[i].b].push_back(i);}
        on.assign(e.size(),1);
    }
    void build(int id,const vector<int>&fixed){
        ar h=dec(id),other=dec(all-id),step{},deg{};n=1;
        for(int t=0;t<m;t++){step[t]=n;n*=1+h[t];deg[t]=16-sum(adj[t],other);}
        lev.resize(n);gid.resize(n);
        struct Test{int x,y,p,q;vector<int>cx,cy;};
        vector<Test>test;
        for(auto [x,y]:rect){
            int p=sum(x,h),q=sum(y,other);
            if(!q||!p)continue;
            Test b{x,y,p,q,{},{}};
            for(int k=0;k<nc;k++){
                int a=cl[k]&x,c=cl[k]&y;
                if(sum(a,h)+min(2*q,2*p+1)>K)b.cx.push_back(a);
                if(sum(c,h)+min(2*p,2*q+1)>K)b.cy.push_back(c);
            }
            test.push_back(b);
        }
        for(int s=0;s<n;s++){
            ar a{},rem{};int g=0,mask=0;
            for(int t=0;t<m;t++){
                a[t]=s/step[t]%(1+h[t]);rem[t]=h[t]-a[t];
                lev[s]+=a[t];g+=a[t]*st[t];if(rem[t])mask|=1<<t;
            }
            gid[s]=g;
            if(!mask)continue;
            if(!fixed.empty())mask&=1<<fixed[lev[s]];
            for(auto &b:test){
                int p=sum(b.x,a),q=b.q,lr=min(2*q,2*p+1),rl=min(2*p,2*q+1);
                bool bad=false;
                for(int c:b.cx)if(sum(c,rem)+lr>K){bad=true;break;}
                if(!bad)for(int c:b.cy)if(sum(c,rem)+rl>K){bad=true;break;}
                if(bad){mask=0;break;}
                int ts=mask&b.x;
                while(ts){int t=__builtin_ctz((unsigned)ts);ts&=ts-1;
                    if(lr+d[id-g].r[t]>K)mask^=1<<t;
                }
            }
            for(int t=0;t<m;t++)if(mask>>t&1){
                int c=max({d[id-g].r[t]-1,K-2-2*lev[s],K-1-2*deg[t]});
                e.push_back({s,s+step[t],t,c});
            }
        }
        index();
    }
    int shortest(){
        ff.assign(n,INF);bb.assign(n,INF);ff[0]=bb[n-1]=0;
        for(int s=0;s<n;s++)if(ff[s]<INF)for(int i:out[s])if(on[i]){
            auto v=e[i];ff[v.b]=min(ff[v.b],ff[s]+v.c);
        }
        for(int s=n-1;s>=0;s--)for(int i:out[s])if(on[i]){
            auto v=e[i];bb[s]=min(bb[s],bb[v.b]+v.c);
        }
        return ff.back();
    }
    int via(int i)const{auto v=e[i];return ff[v.a]+v.c+bb[v.b];}
    vector<int> shrink(){
        vector<int>ids,map(n,-1),lv,gi;
        for(int i=0;i<(int)e.size();i++)if(on[i]){
            ids.push_back(i);map[e[i].a]=map[e[i].b]=0;
        }
        assert(map.front()==0&&map.back()==0);
        for(int s=0;s<n;s++)if(map[s]==0){map[s]=lv.size();lv.push_back(lev[s]);gi.push_back(gid[s]);}
        vector<E>ee;
        for(int i:ids){auto u=e[i];ee.push_back({map[u.a],map[u.b],u.t,u.c});}
        e.swap(ee);gid.swap(gi);lev.swap(lv);n=lev.size();index();return ids;
    }
    void tails(){
        int ne=e.size();
        if((long long)ne*n>1800000)return;
        vector<B>H((long long)ne*n,NA),J((long long)ne*n,NA);
        for(int s=n-1;s>=0;s--)for(int t=s+1;t<n;t++)if(lev[t]>lev[s]){
            for(int i:out[s]){
                auto u=e[i];int z=NA;
                if(u.b==t)z=1;
                else if(lev[t]>lev[s]+1)for(int j:in[t]){
                    auto v=e[j];int h=H[(long long)i*n+v.a];
                    if(red(u.t,v.t))h=max(h,1+J[(long long)j*n+u.b]);
                    z=min(z,h);
                }
                H[(long long)i*n+t]=z;
            }
            for(int j:in[t]){
                auto v=e[j];int z=NA;
                if(v.a==s)z=1;
                else if(lev[t]>lev[s]+1)for(int i:out[s]){
                    auto u=e[i];int h=J[(long long)j*n+u.b];
                    if(red(u.t,v.t))h=max(h,1+H[(long long)i*n+v.a]);
                    z=min(z,h);
                }
                J[(long long)j*n+s]=z;
            }
        }
        for(int i=0;i<ne;i++){
            int b=H[(long long)i*n+n-1];
            if(b>K)on[i]=0;else e[i].c=max(e[i].c,b-1);
        }
    }
};
struct Pair{
    D x,y;vector<B>ok;
    bool compact(){
        int a=x.shortest(),b=y.shortest();if(a+b>budget)return false;
        int ny=y.e.size();
        for(int i=0;i<(int)x.e.size();i++)if(x.via(i)+b>budget)x.on[i]=0;
        for(int j=0;j<ny;j++)if(y.via(j)+a>budget)y.on[j]=0;
        auto I=x.shrink(),J=y.shrink();
        if(!ok.empty()){
            vector<B>z((long long)I.size()*J.size());
            for(int i=0;i<(int)I.size();i++)for(int j=0;j<(int)J.size();j++)
                z[(long long)i*J.size()+j]=ok[(long long)I[i]*ny+J[j]];
            ok.swap(z);
        }
        return true;
    }
    void dp(bool inward,vector<B>&X,vector<B>&Y){
        int ny=y.e.size();
        X.assign((long long)x.e.size()*y.n,NA);Y.assign((long long)ny*x.n,NA);
        for(int ii=0;ii<x.n;ii++){
            int s=inward?x.n-1-ii:ii;
            for(int jj=0;jj<y.n;jj++){
                int t=inward?y.n-1-jj:jj;
                auto &floor=d[all-x.gid[s]-y.gid[t]];
                for(int i:x.out[s]){
                    auto e=x.e[i];int z=NA;
                    if(inward?t==y.n-1:t==0)z=1;
                    else for(int j:(inward?y.out[t]:y.in[t]))if(ok[(long long)i*ny+j]){
                        auto f=y.e[j];int a=X[(long long)i*y.n+(inward?f.b:f.a)];
                        if(red(e.t,f.t))a=max(a,1+Y[(long long)j*x.n+(inward?e.b:e.a)]);
                        z=min(z,a);
                    }
                    X[(long long)i*y.n+t]=inward?max(z,(int)floor.r[e.t]):z;
                }
                for(int j:y.out[t]){
                    auto f=y.e[j];int z=NA;
                    if(inward?s==x.n-1:s==0)z=1;
                    else for(int i:(inward?x.out[s]:x.in[s]))if(ok[(long long)i*ny+j]){
                        auto e=x.e[i];int a=Y[(long long)j*x.n+(inward?e.b:e.a)];
                        if(red(e.t,f.t))a=max(a,1+X[(long long)i*y.n+(inward?f.b:f.a)]);
                        z=min(z,a);
                    }
                    Y[(long long)j*x.n+s]=inward?max(z,(int)floor.r[f.t]):z;
                }
            }
        }
    }
    int support(D&a,D&b,bool trans){
        int ny=y.e.size(),ch=0;
        a.shortest();
        vector<int>f(b.n),g(b.n);
        for(int i=0;i<(int)a.e.size();i++)if(a.on[i]){
            auto at=[&](int j)->B&{return ok[trans?(long long)j*ny+i:(long long)i*ny+j];};
            int lim=budget-a.via(i);
            fill(f.begin(),f.end(),INF);f[0]=0;
            for(int s=0;s<b.n;s++)if(f[s]<=lim)for(int j:b.out[s])if(b.on[j]&&at(j)){
                auto e=b.e[j];f[e.b]=min(f[e.b],f[s]+e.c);
            }
            if(f.back()>lim){a.on[i]=0;ch++;continue;}
            fill(g.begin(),g.end(),INF);g.back()=0;
            for(int s=b.n-1;s>=0;s--)for(int j:b.out[s])if(b.on[j]&&at(j)){
                auto e=b.e[j];g[s]=min(g[s],g[e.b]+e.c);
                if(f[s]+e.c+g[e.b]>lim){at(j)=0;ch++;}
            }
        }
        return ch;
    }
    int tighten(){
        long long pairs=(long long)x.e.size()*y.e.size();
        if(pairs>8000000)return -2;
        if(ok.empty())ok.assign(pairs,1);
        vector<B>P,Q,R,S;dp(false,P,Q);dp(true,R,S);
        int ny=y.e.size(),ch=0;
        for(int i=0;i<(int)x.e.size();i++){
            auto e=x.e[i];int tail=R[(long long)i*y.n+y.n-1];
            if(tail>K){x.on[i]=0;ch++;continue;}
            x.e[i].c=max(x.e[i].c,tail-1);
            for(int j=0;j<ny;j++)if(ok[(long long)i*ny+j]){
                auto f=y.e[j];int p=P[(long long)i*y.n+f.a],q=Q[(long long)j*x.n+e.a],
                    r=R[(long long)i*y.n+f.b],s=S[(long long)j*x.n+e.b];
                if(max(p+r,q+s)>K+1||(red(e.t,f.t)&&max(p+s,q+r)>K)){
                    ok[(long long)i*ny+j]=0;ch++;
                }
            }
        }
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
clk::time_point deadline,endcut;
long long nodes=0;vector<int>witness;
int dfs(Pair&p){
    nodes++;
    while(true){
        if(clk::now()>endcut)return -1;
        if(!p.compact())return 0;
        p.x.tails();p.y.tails();
        if(!p.compact())return 0;
        int c=p.tighten();if(c<=0)break;
    }
    bool side=false;vector<int>pick;
    for(int o=0;o<2;o++){
        auto &a=o?p.y:p.x;vector<vector<int>>z(16);
        for(int i=0;i<(int)a.e.size();i++)if(a.on[i])z[a.lev[a.e[i].a]].push_back(i);
        for(auto &v:z)if(v.empty())return 0;
        else if(v.size()>1&&(pick.empty()||v.size()<pick.size())){pick=v;side=o;}
    }
    if(pick.empty()){
        vector<int>v(32);
        for(int o=0;o<2;o++){
            auto&a=o?p.y:p.x;
            for(int i=0;i<(int)a.e.size();i++)if(a.on[i]){
                auto e=a.e[i];v[o?31-a.lev[e.a]:a.lev[e.a]]=e.t;
            }
        }
        if(maxrank(v)<=K){witness=v;return 1;}return 0;
    }
    for(int i:pick){
        Pair q=p;auto &a=side?q.y:q.x;
        for(int j:pick)if(j!=i)a.on[j]=0;
        int r=dfs(q);if(r)return r;
    }return 0;
}
int main(int argc,char**argv){
    K=atoi(argv[1]);int ms=atoi(argv[2]),per=atoi(argv[3]),fixed=atoi(argv[4]);
    cin>>m>>nc;for(int t=0;t<m;t++)cin>>w[t];for(int t=0;t<m;t++)cin>>adj[t];
    for(int i=0;i<nc;i++)cin>>cl[i];
    vector<int>a,b;
    if(fixed){
        a.resize(16);b.resize(16);for(int&t:a)cin>>t;for(int&t:b)cin>>t;reverse(b.begin(),b.end());
    }
    init();int bgt=2*(M(32)-d[all].e);
    vector<int>todo;
    for(int p:half){
        int q=all-p;
        if(max((int)d[p].pre,M(16)-2*d[p].e+d[p].h)
          +max((int)d[q].pre,M(16)-2*d[q].e+d[q].h)<=bgt)todo.push_back(p);
    }
    if(fixed){int p=0;for(int t:a)p+=st[t];todo={p};}
    int finished=0,open=0,sat=0;
    vector<int>unresolved;
    deadline=clk::now()+chrono::milliseconds(ms);
    for(int i=0;i<(int)todo.size();i++){
        if(clk::now()>deadline)break;
        int p=todo[i],q=all-p;
        budget=32*(K-1)-2*(d[all].e-d[p].e-d[q].e);
        Pair z;z.x.build(p,a);z.y.build(q,b);
        endcut=min(deadline,clk::now()+chrono::milliseconds(per));
        int r=dfs(z);
        if(r==1){sat=1;break;}
        if(r<0){open++;unresolved.push_back(p);}
        finished++;
    }
    cout<<"half "<<half.size()<<" eligible "<<todo.size()<<" examined "<<finished<<" timed "<<open
        <<" unstarted "<<todo.size()-finished-sat<<" nodes "<<nodes<<" status "
        <<(sat?"SAT":finished==(int)todo.size()&&!open?"UNSAT":"OPEN")<<endl;
    if(sat){cout<<"word";for(int t:witness)cout<<" "<<t;cout<<endl;}
    if(open&&open<100){cout<<"timed split IDs";for(int p:unresolved)cout<<" "<<p;cout<<endl;}
}
'''
def run(exe, g, w, cap, ms, per, fixed=()):
    G=nx.from_graph6_bytes(g.encode())
    C=[sum(1<<j for j in c) for c in nx.find_cliques(nx.complement(G))]
    A=[sum(1<<j for j in G[i]) for i in range(len(G))]
    data=[len(w),len(C),*w,*A,*C,*fixed]
    p=subprocess.run([str(exe),str(cap),str(ms),str(per),str(int(bool(fixed)))],
                     input=" ".join(map(str,data)),text=True,capture_output=True,check=True,
                     timeout=ms/1000+15)
    print(g,w,"cap",cap,p.stdout.strip(),flush=True)
    if "status SAT" in p.stdout:
        v=list(map(int,p.stdout.splitlines()[1].split()[1:]))
        assert [v.count(t) for t in range(len(w))]==list(w)
        blue=lambda i,j:(A[v[i]]>>v[j])&1
        L,R={},{}
        for j in range(32):
            L[j,j]=R[j,j]=1
            for i in reversed(range(j)):
                x,y=R[i,j-1],L[i+1,j]
                L[i,j],R[i,j]=(y,x) if blue(i,j) else (max(y,1+x),max(x,1+y))
        ranks=max(L.values()),max(R.values())
        assert max(ranks)<=cap
        tri=sum(blue(i,j)&blue(j,k)&blue(i,k) for i,j,k in combinations(range(32),3))
        mask=sum(blue(i,j)<<k for k,(i,j) in enumerate(combinations(range(32),2)))
        assert tri==0 and mask.bit_count()==194
        if cap==13:print("COUNTEREXAMPLE:",hex(mask),"ranks",ranks,"blue triangles",tri,"of 4960")
    return p.stdout

with TemporaryDirectory(prefix="allcuts194-") as tmp:
    path=Path(tmp);(path/"test.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"test.cpp"),"-o",str(path/"test")],check=True)
    near=[4,0,4,6,1,6,4,6,1,6,3,3,6,3,4,10,3,9,7,10,10,7,5,7,5,7,5,7,5,2,8,5]
    assert "status SAT" in run(path/"test","J@JGirWwdE?",[near.count(t) for t in range(11)],
                               14,3000,3000,near)
    start=monotonic()
    weights=[(2,5,4,4,5,3,3,6),(2,5,4,5,5,3,3,5),(2,6,4,4,5,3,3,5)]
    for i,w in enumerate(weights):
        ms=int(1000*(248-(monotonic()-start))/(3-i))
        if ms<1000:break
        if "status SAT" in run(path/"test","G`UkbC",w,13,ms,2500):break
```
