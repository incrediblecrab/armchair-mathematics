```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import networkx as nx

# Case 104: represent every order of each half by a path in its multiset DAG.
# Test pairs of transitions using lower bounds on red chains both outside and
# inside the two endpoints. For each surviving transition, the OTHER half
# must still have a complete compatible path, not just one edge at each depth.
v = [4,0,4,6,1,6,4,6,1,6,3,3,6,3,4,10,3,9,7,10,10,7,5,7,5,7,5,7,5,2,8,5]
G = nx.from_graph6_bytes(b"J@JGirWwdE?")
adj = [sum(1<<j for j in G[i]) for i in range(len(G))]
cs = [sum(1<<j for j in c) for c in nx.find_cliques(nx.complement(G))]
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using B=uint8_t;
using ar=array<int,11>;
const int INF=60;
int adj[11],v[2][16],K,nt,cl[64],nc;
bool red(int x,int y){return !(adj[x]>>y&1);}
int M(int n){return n*(n-1)/2-max(0,n-K)*(max(0,n-K)+1)/2;}
struct Edge{int a,b,t;bool on=true;};
struct DAG{
    int n=1,ne=0,es=0;
    ar w{},stride{};
    vector<ar> a;
    vector<vector<int>> in,out;
    vector<Edge> e;
    vector<int> depth;
    vector<ar> rank;
    vector<B> P,R;
    vector<int> port,ff,bb;
    void init(int side,int project){
        for(int t:v[side])w[t]++;
        for(int t=0;t<11;t++){stride[t]=n;n*=w[t]+1;}
        a.resize(n);in.resize(n);out.resize(n);depth.resize(n);rank.resize(n);
        vector<int> proj;
        for(int t:v[side])if(project>>t&1)proj.push_back(t);
        for(int s=0;s<n;s++){
            int u=-1,np=0;
            for(int t=0;t<11;t++){
                a[s][t]=s/stride[t]%(1+w[t]);
                depth[s]+=a[s][t];
                if(a[s][t])u=t;
                if(project>>t&1)np+=a[s][t];
            }
            if(u!=-1){
                es+=s==n-1?0:0;
                for(int t=0;t<11;t++)if(a[s][t]){
                    int z=1;
                    if(depth[s]>1){
                        z=INF;
                        for(int b=0;b<11;b++)if(a[s][b]>(t==b)){
                            int r=rank[s-stride[b]][t];
                            if(red(t,b))r=max(r,1+rank[s-stride[t]][b]);
                            z=min(z,r);
                        }
                    }
                    rank[s][t]=z;
                }
            }
            for(int t=0;t<11;t++)if(a[s][t]<w[t]){
                if((project>>t&1) && (np==(int)proj.size() || t!=proj[np]))continue;
                int b=s+stride[t];
                out[s].push_back(ne);in[b].push_back(ne);
                e.push_back({s,b,t,true});ne++;
            }
        }
        for(int t=0;t<11;t++)for(int u=0;u<11;u++)if(red(t,u))
            es+=w[t]*(w[u]-(t==u));
        es/=2;
    }
    void cost(DAG&d){
        port.resize(ne);
        for(int i=0;i<ne;i++){
            Edge &u=e[i];int deg=0;
            for(int j=0;j<11;j++)if(red(u.t,j))deg+=d.w[j];
            port[i]=max({rank[n-1-u.a][u.t]-1,K-2-2*depth[u.a],K-1-2*deg});
        }
    }
    int shortest(){
        ff.assign(n,10000);bb.assign(n,10000);
        ff[0]=bb[n-1]=0;
        for(int s=0;s<n;s++)for(int i:out[s])if(e[i].on)
            ff[e[i].b]=min(ff[e[i].b],ff[s]+port[i]);
        for(int s=n-1;s>=0;s--)for(int i:out[s])if(e[i].on)
            bb[s]=min(bb[s],bb[e[i].b]+port[i]);
        return ff.back();
    }
};
DAG x,y;
vector<B> ok;
inline B& pairat(int i,int j){return ok[(long long)i*y.ne+j];}
void fillDP(bool inward){
    // Outward: P[e,T] ends at e and uses a prefix T of the other half.
    // Inward: R[e,T] starts at e and uses the still-unconsumed suffix.
    // For each possible next opposite edge, skipping it or taking a red
    // edge gives a lower bound. Minimize over compatible opposite edges.
    auto &X=inward?x.R:x.P,&Y=inward?y.R:y.P;
    X.assign((long long)x.ne*y.n,INF);Y.assign((long long)y.ne*x.n,INF);
    for(int ii=0;ii<x.n;ii++){
        int s=inward?x.n-1-ii:ii;
        for(int jj=0;jj<y.n;jj++){
            int t=inward?y.n-1-jj:jj;
            for(int i:x.out[s])if(x.e[i].on){
                auto e=x.e[i];int z=INF;
                if(inward?t==y.n-1:t==0)z=inward?x.rank[x.n-1-s][e.t]:1;
                else for(int j:(inward?y.out[t]:y.in[t]))if(y.e[j].on && pairat(i,j)){
                    auto f=y.e[j];
                    int p=X[(long long)i*y.n+(inward?f.b:f.a)];
                    if(red(e.t,f.t))
                        p=max(p,1+Y[(long long)j*x.n+(inward?e.b:e.a)]);
                    z=min(z,p);
                }
                X[(long long)i*y.n+t]=z;
            }
            for(int j:y.out[t])if(y.e[j].on){
                auto f=y.e[j];int z=INF;
                if(inward?s==x.n-1:s==0)z=inward?y.rank[y.n-1-t][f.t]:1;
                else for(int i:(inward?x.out[s]:x.in[s]))if(x.e[i].on && pairat(i,j)){
                    auto e=x.e[i];
                    int p=Y[(long long)j*x.n+(inward?e.b:e.a)];
                    if(red(e.t,f.t))
                        p=max(p,1+X[(long long)i*y.n+(inward?f.b:f.a)]);
                    z=min(z,p);
                }
                Y[(long long)j*x.n+s]=z;
            }
        }
    }
}
long long propagate(bool transpose){
    DAG &a=transpose?y:x,&b=transpose?x:y;
    long long changes=0;
    vector<B> f(b.n),g(b.n);
    for(int i=0;i<a.ne;i++)if(a.e[i].on){
        auto at=[&](int j)->B&{return transpose?pairat(j,i):pairat(i,j);};
        fill(f.begin(),f.end(),0);f[0]=1;
        for(int s=0;s<b.n;s++)if(f[s])for(int j:b.out[s])
            if(b.e[j].on && at(j))f[b.e[j].b]=1;
        if(!f.back()){a.e[i].on=false;changes++;continue;}
        fill(g.begin(),g.end(),0);g.back()=1;
        for(int s=b.n-1;s>=0;s--)if(f[s])
            for(int j:b.out[s])if(b.e[j].on && at(j) && g[b.e[j].b]){g[s]=1;break;}
        for(int j=0;j<b.ne;j++)if(b.e[j].on && at(j) && (!f[b.e[j].a] || !g[b.e[j].b])){
            at(j)=0;changes++;
        }
    }
    return changes;
}
int main(int argc,char**argv){
    K=atoi(argv[1]);int px=atoi(argv[2]),py=atoi(argv[3]),iters=atoi(argv[4]);
    for(int&i:adj)cin>>i;for(auto&side:v)for(int &t:side)cin>>t;
    cin>>nc;for(int i=0;i<nc;i++)cin>>cl[i];
    x.init(0,px);y.init(1,py);x.cost(y);y.cost(x);
    ok.assign((long long)x.ne*y.ne,1);
    int ec=0;
    for(int i=0;i<11;i++)for(int j=0;j<11;j++)if(red(i,j))ec+=x.w[i]*y.w[j];
    int budget=32*(K-1)-2*ec;
    for(int it=0;it<iters;it++){
        long long changed=0,live=0;
        int fx=x.shortest(),fy=y.shortest();
        if(fx+fy>budget){cout<<"UNSAT by crossing capacity "<<fx<<"+"<<fy<<">"<<budget<<endl;return 0;}
        auto prune=[&](DAG&d,int other){
            for(int i=0;i<d.ne;i++)if(d.e[i].on){
                auto e=d.e[i];if(d.ff[e.a]+d.port[i]+d.bb[e.b]+other>budget){
                    d.e[i].on=false;changed++;
                }
            }
        };
        prune(x,fy);prune(y,fx);
        fillDP(false);fillDP(true);
        for(int i=0;i<x.ne;i++)if(x.e[i].on){
            auto e=x.e[i];
            for(int j=0;j<y.ne;j++)if(y.e[j].on && pairat(i,j)){
                auto f=y.e[j];
                int p=x.P[(long long)i*y.n+f.a],q=y.P[(long long)j*x.n+e.a];
                int r=x.R[(long long)i*y.n+f.b],s=y.R[(long long)j*x.n+e.b];
                if(max(p+r,q+s)>K+1 || (red(e.t,f.t)&&max(p+s,q+r)>K)){
                    pairat(i,j)=0;changed++;
                }else live++;
            }
        }
        changed+=propagate(false);changed+=propagate(true);
        int nx=0,ny=0;for(auto e:x.e)nx+=e.on;for(auto e:y.e)ny+=e.on;
        cout<<"round "<<it<<" active "<<nx<<"/"<<x.ne<<" "<<ny<<"/"<<y.ne
            <<" rank-compatible pairs "<<live<<" reductions "<<changed<<endl;
        if(!nx||!ny){cout<<"UNSAT by path consistency"<<endl;return 0;}
        if(!changed)break;
    }
    cout<<"OPEN"<<endl;
}
'''
# In both halves the DAG reads from the outside inward.
data = " ".join(map(str, [*adj,*v[:16],*v[16:][::-1],len(cs),*cs]))
with TemporaryDirectory(prefix="dag194-") as tmp:
    path=Path(tmp)
    (path/"dag.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"dag.cpp"),"-o",str(path/"dag")],check=True)
    mask=lambda *ts:sum(1<<t for t in ts)
    for K,px,py,it in [(14,2047,2047,5),(13,0,0,5),
                       (13,0,mask(5,7),7),(13,mask(4,6),0,7),
                       (13,mask(3,4,6),0,7),(13,0,mask(5,7,10),7)]:
        try:
            p=subprocess.run([str(path/"dag"),str(K),str(px),str(py),str(it)],
                             input=data,text=True,capture_output=True,check=True,timeout=40)
        except subprocess.TimeoutExpired as e:
            print("Cap/projections",K,px,py,"TIME LIMIT (not exclusion)",(e.stdout or b"").decode(),flush=True)
            continue
        print("Cap/projections",K,px,py,p.stdout.strip(),sep="\n",flush=True)
        if K==14:assert "OPEN" in p.stdout
        if K==13 and px==py==0 and "UNSAT" in p.stdout:break
```
