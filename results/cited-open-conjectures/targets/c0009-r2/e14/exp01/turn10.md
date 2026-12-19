```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import networkx as nx

# Finish the near-miss cut by branching on transitions of the two order DAGs.
# At every branch, recompute within-half rank bounds on the restricted DAGs.
# A transition must have a complete compatible path in the opposite half
# whose *cost*, together with its own half's cost, fits the crossing budget.
v0 = [4,0,4,6,1,6,4,6,1,6,3,3,6,3,4,10,3,9,7,10,10,7,5,7,5,7,5,7,5,2,8,5]
G = nx.from_graph6_bytes(b"J@JGirWwdE?")
adj = [sum(1 << j for j in G[i]) for i in range(11)]
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using B=uint8_t;
using ar=array<int,11>;
using clk=chrono::steady_clock;
const int INF=10000,NA=80;
int K,A[11],budget;
long long nodes=0,rounds=0,leaves=0,branches=0;
int maxdepth=0;
clk::time_point deadline;
vector<int>witness;
bool red(int i,int j){return !(A[i]>>j&1);}
struct Edge{int a,b,t,c;};
struct D{
    int n;
    vector<int>lev,ff,bb;
    vector<Edge>e;
    vector<vector<int>>in,out;
    ar w{};
    vector<B>on;
    void index(){
        in.assign(n,{});out.assign(n,{});
        for(int i=0;i<(int)e.size();i++){out[e[i].a].push_back(i);in[e[i].b].push_back(i);}
        on.assign(e.size(),1);
    }
    void init(const vector<int>&v,const ar&other,bool fixed){
        for(int t:v)w[t]++;
        ar step{};n=1;
        for(int t=0;t<11;t++){step[t]=n;n*=w[t]+1;}
        lev.resize(n);
        vector<ar>r(n);
        for(int s=0;s<n;s++){
            ar a{};
            for(int t=0;t<11;t++){a[t]=s/step[t]%(1+w[t]);lev[s]+=a[t];}
            for(int t=0;t<11;t++)if(a[t]){
                int z=lev[s]==1?1:NA;
                for(int u=0;u<11;u++)if(a[u]>(t==u)){
                    int y=r[s-step[u]][t];
                    if(red(t,u))y=max(y,1+r[s-step[t]][u]);
                    z=min(z,y);
                }
                r[s][t]=z;
            }
        }
        for(int s=0;s<n;s++)for(int t=0;t<11;t++)
            if(s/step[t]%(1+w[t])<w[t] && (!fixed || t==v[lev[s]])){
                int deg=0;for(int u=0;u<11;u++)if(red(t,u))deg+=other[u];
                e.push_back({s,s+step[t],t,max({r[n-1-s][t]-1,K-2-2*lev[s],K-1-2*deg})});
            }
        index();
    }
    int shortest(){
        ff.assign(n,INF);bb.assign(n,INF);ff[0]=bb[n-1]=0;
        for(int s=0;s<n;s++)for(int i:out[s])if(on[i]){
            auto f=e[i];ff[f.b]=min(ff[f.b],ff[s]+f.c);
        }
        for(int s=n-1;s>=0;s--)for(int i:out[s])if(on[i]){
            auto f=e[i];bb[s]=min(bb[s],bb[f.b]+f.c);
        }
        return ff.back();
    }
    int via(int i)const{auto f=e[i];return ff[f.a]+f.c+bb[f.b];}
    vector<int> shrink(){
        vector<int>ids,map(n,-1),lv;
        for(int i=0;i<(int)e.size();i++)if(on[i]){
            ids.push_back(i);map[e[i].a]=map[e[i].b]=0;
        }
        assert(map[0]==0&&map[n-1]==0);
        for(int s=0;s<n;s++)if(map[s]==0){map[s]=lv.size();lv.push_back(lev[s]);}
        vector<Edge>ee;
        for(int i:ids){auto f=e[i];ee.push_back({map[f.a],map[f.b],f.t,f.c});}
        e.swap(ee);lev.swap(lv);n=lev.size();index();return ids;
    }
    vector<int> tails(){
        // H[e,t] starts at the outer endpoint e and uses a word ending
        // at state t. J[f,s] starts at the inner endpoint f and uses a
        // word beginning at s. Minima can relax overlap, never overstate
        // a rank on any admissible path.
        int ne=e.size();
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
        vector<int>b(ne);
        for(int i=0;i<ne;i++){
            b[i]=H[(long long)i*n+n-1];
            e[i].c=max(e[i].c,b[i]-1);
            if(b[i]>K)on[i]=0;
        }
        return b;
    }
};
struct Pair{
    D x,y;
    vector<B>ok;
    bool compact(){
        int a=x.shortest(),b=y.shortest();
        if(a+b>budget)return false;
        int ny=y.e.size();
        for(int i=0;i<(int)x.e.size();i++)if(x.via(i)+b>budget)x.on[i]=0;
        for(int j=0;j<ny;j++)if(y.via(j)+a>budget)y.on[j]=0;
        auto I=x.shrink(),J=y.shrink();
        vector<B>sm((long long)I.size()*J.size(),1);
        if(!ok.empty())for(int i=0;i<(int)I.size();i++)for(int j=0;j<(int)J.size();j++)
            sm[(long long)i*J.size()+j]=ok[(long long)I[i]*ny+J[j]];
        sm.swap(ok);return true;
    }
    void transpose(){
        int nx=x.e.size(),ny=y.e.size();
        vector<B>t(ok.size());
        for(int i=0;i<nx;i++)for(int j=0;j<ny;j++)t[(long long)j*nx+i]=ok[(long long)i*ny+j];
        ok.swap(t);swap(x,y);
    }
    int support(){
        int ny=y.e.size(),ch=0;
        x.shortest();
        vector<int>f(y.n),g(y.n);
        for(int i=0;i<(int)x.e.size();i++)if(x.on[i]){
            B*z=ok.data()+(long long)i*ny;
            int lim=budget-x.via(i);
            fill(f.begin(),f.end(),INF);f[0]=0;
            for(int s=0;s<y.n;s++)if(f[s]<=lim)for(int j:y.out[s])if(z[j]&&y.on[j]){
                auto e=y.e[j];f[e.b]=min(f[e.b],f[s]+e.c);
            }
            if(f.back()>lim){x.on[i]=0;ch++;continue;}
            fill(g.begin(),g.end(),INF);g.back()=0;
            for(int s=y.n-1;s>=0;s--)if(f[s]<=lim)for(int j:y.out[s])if(z[j]&&y.on[j]){
                auto e=y.e[j];g[s]=min(g[s],g[e.b]+e.c);
                if(f[s]+e.c+g[e.b]>lim){z[j]=0;ch++;}
            }
            for(int j=0;j<ny;j++)if(z[j]&&f[y.e[j].a]>lim){z[j]=0;ch++;}
        }
        return ch;
    }
    void dp(bool inward,vector<B>&X,vector<B>&Y,const vector<int>&h,const vector<int>&k){
        int ny=y.e.size();
        X.assign((long long)x.e.size()*y.n,NA);Y.assign((long long)ny*x.n,NA);
        for(int ii=0;ii<x.n;ii++){
            int s=inward?x.n-1-ii:ii;
            for(int jj=0;jj<y.n;jj++){
                int t=inward?y.n-1-jj:jj;
                for(int i:x.out[s])if(x.on[i]){
                    auto e=x.e[i];int z=NA;
                    if(inward?t==y.n-1:t==0)z=inward?h[i]:1;
                    else for(int j:(inward?y.out[t]:y.in[t]))if(y.on[j]&&ok[(long long)i*ny+j]){
                        auto f=y.e[j];int a=X[(long long)i*y.n+(inward?f.b:f.a)];
                        if(red(e.t,f.t))a=max(a,1+Y[(long long)j*x.n+(inward?e.b:e.a)]);
                        z=min(z,a);
                    }
                    X[(long long)i*y.n+t]=z;
                }
                for(int j:y.out[t])if(y.on[j]){
                    auto f=y.e[j];int z=NA;
                    if(inward?s==x.n-1:s==0)z=inward?k[j]:1;
                    else for(int i:(inward?x.out[s]:x.in[s]))if(x.on[i]&&ok[(long long)i*ny+j]){
                        auto e=x.e[i];int a=Y[(long long)j*x.n+(inward?e.b:e.a)];
                        if(red(e.t,f.t))a=max(a,1+X[(long long)i*y.n+(inward?f.b:f.a)]);
                        z=min(z,a);
                    }
                    Y[(long long)j*x.n+s]=z;
                }
            }
        }
    }
    int tighten(){
        auto h=x.tails(),k=y.tails();
        int a=x.shortest(),b=y.shortest();
        if(a+b>budget)return -1;
        vector<B>P,Q,R,S;
        dp(false,P,Q,h,k);dp(true,R,S,h,k);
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
        ch+=support();transpose();ch+=support();transpose();
        return ch;
    }
};
int exact(const vector<int>&v){
    int L[32],R[32],best=1;
    for(int j=0;j<32;j++){
        L[j]=R[j]=1;
        for(int i=j-1;i>=0;i--){
            int x=R[i],y=L[i+1];
            L[i]=red(v[i],v[j])?max(y,1+x):y;
            R[i]=red(v[i],v[j])?max(x,1+y):x;
            best=max({best,L[i],R[i]});
        }
    }return best;
}
int search(Pair&p,int dep){
    nodes++;maxdepth=max(maxdepth,dep);
    while(true){
        if(clk::now()>deadline)return -1;
        if(!p.compact())return 0;
        rounds++;
        int c=p.tighten();if(c<0)return 0;
        if(!c)break;
    }
    vector<int>pick;bool side=false;
    for(int o=0;o<2;o++){
        D &d=o?p.y:p.x;
        vector<vector<int>>lev(16);
        for(int i=0;i<(int)d.e.size();i++)if(d.on[i])lev[d.lev[d.e[i].a]].push_back(i);
        for(auto&z:lev)if(z.empty())return 0;
        else if(z.size()>1&&(pick.empty()||z.size()<pick.size())){pick=z;side=o;}
    }
    if(pick.empty()){
        leaves++;vector<int>v;
        for(int o=0;o<2;o++){
            D&d=o?p.y:p.x;
            vector<int>u(16);
            for(int i=0;i<(int)d.e.size();i++)if(d.on[i])u[d.lev[d.e[i].a]]=d.e[i].t;
            if(o)reverse(u.begin(),u.end());
            v.insert(v.end(),u.begin(),u.end());
        }
        if(exact(v)<=K){witness=v;return 1;}return 0;
    }
    branches++;
    for(int i:pick){
        Pair q=p;D&d=side?q.y:q.x;
        for(int j:pick)if(j!=i)d.on[j]=0;
        int r=search(q,dep+1);if(r!=0)return r;
    }return 0;
}
int main(int argc,char**argv){
    K=atoi(argv[1]);int fixed=atoi(argv[2]);
    for(int &a:A)cin>>a;
    vector<int>v(32);for(int&t:v)cin>>t;
    vector<int>a(v.begin(),v.begin()+16),b(v.rbegin(),v.rbegin()+16);
    ar u{},z{};for(int t:a)u[t]++;for(int t:b)z[t]++;
    int ec=0;for(int t:a)for(int s:b)ec+=red(t,s);
    budget=32*(K-1)-2*ec;
    Pair p;p.x.init(a,z,fixed&1);p.y.init(b,u,fixed&2);
    deadline=clk::now()+chrono::milliseconds(atoi(argv[3]));
    int r=search(p,0);
    cout<<(r==1?"SAT":r==0?"UNSAT":"OPEN")<<" nodes "<<nodes<<" branches "<<branches
        <<" rounds "<<rounds<<" leaves "<<leaves<<" depth "<<maxdepth<<endl;
    if(r==1){for(int t:witness)cout<<t<<" ";cout<<endl;}
}
'''
def verify(v, cap):
    assert sorted(v) == sorted(v0)
    L,R={},{}
    B=lambda i,j:G.has_edge(v[i],v[j])
    for j in range(32):
        L[j,j]=R[j,j]=1
        for i in reversed(range(j)):
            x,y=R[i,j-1],L[i+1,j]
            L[i,j],R[i,j]=(y,x) if B(i,j) else (max(y,x+1),max(x,y+1))
    ranks=max(L.values()),max(R.values())
    assert max(ranks)<=cap
    triples=sum(B(i,j) and B(i,k) and B(j,k) for i,j,k in combinations(range(32),3))
    mask=sum(int(B(i,j))<<k for k,(i,j) in enumerate(combinations(range(32),2)))
    assert triples==0 and mask.bit_count()==194
    if cap==13:
        print("COUNTEREXAMPLE:",hex(mask),"ranks",ranks,"blue triangles",triples,"of 4960",
              "order",v,flush=True)
    return ranks

with TemporaryDirectory(prefix="cut-proof-") as tmp:
    path=Path(tmp)
    (path/"dag.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"dag.cpp"),"-o",str(path/"dag")],check=True)
    def run(v,K,fixed,sec):
        p=subprocess.run([str(path/"dag"),str(K),str(fixed),str(int(sec*1000))],
                         input=" ".join(map(str,adj+v)),text=True,capture_output=True,
                         check=True,timeout=sec+25)
        lines=p.stdout.splitlines()
        if lines[0].startswith("SAT"):
            order=list(map(int,lines[1].split()))
            assert sorted(order[:16])==sorted(v[:16])
            verify(order,K)
        return lines[0]
    start=monotonic()
    for K,fix in [(14,3),(13,3),(14,1)]:
        res=run(v0,K,fix,20)
        print("Control cap",K,"fixed halves bitmask",fix,res,flush=True)
        assert res.startswith("SAT" if K==14 else "UNSAT")
    tests=[("original",v0)]
    for a in sorted(set(v0[:16])):
        for b in sorted(set(v0[16:])):
            if a==b:continue
            u=v0.copy();i=u.index(a);j=u.index(b,16);u[i],u[j]=u[j],u[i]
            tests.append((f"exchange {a},{b}",u))
    counts={}
    for i,(tag,u) in enumerate(tests):
        rem=248-(monotonic()-start)
        if rem<6:break
        t=monotonic()
        res=run(u,13,0,min(rem,95 if i==0 else 15))
        print(tag,"left multiplicities",tuple(u[:16].count(t) for t in range(11)),
              res,"sec",round(monotonic()-t,2),flush=True)
        state=res.split()[0];counts[state]=counts.get(state,0)+1
        if state=="SAT":break
    print("Distinct unrestricted 16|16 cuts of case 104:",counts,
          "out of",len(tests),"original and single-exchange cuts; not a whole-graph exclusion")
```
