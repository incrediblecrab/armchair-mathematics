```python
import itertools, pathlib, shutil, subprocess, tempfile
import networkx as nx

work = pathlib.Path(tempfile.mkdtemp(prefix="balanced12-"))
pieces = {}
for n in range(1, 13):
    d = {}
    trees = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    for G in trees:
        col = nx.algorithms.bipartite.color(G)
        for flip in range(2):
            c = {v: col[v] ^ flip for v in G}
            if max(sum(c.values()), n-sum(c.values())) > 6:
                continue
            def enc(v, p):
                return str(c[v])+"("+''.join(sorted(enc(w,v) for w in G[v] if w != p))+")"
            key = min(enc(v, None) for v in G)
            left = [v for v in G if not c[v]]
            right = [v for v in G if c[v]]
            d[key] = (len(left), len(right), tuple(sum(1 << j for j,v in enumerate(right) if G.has_edge(u,v)) for u in left))
    pieces[n] = sorted(d.items())

forests = []
for k, z in pieces[12]:
    a,b,H = z
    if a == b == 6:
        forests.append((11,H))
for n in range(1,7):
    for k,(a,b,T) in pieces[n]:
        for l,(c,d,U) in pieces[12-n]:
            if a+c == b+d == 6 and (n < 6 or k <= l):
                forests.append((10,T+tuple(v << b for v in U)))
assert all(sum(v.bit_count() for v in H)==h for h,H in forests)
data = ''.join(' '.join(map(str,(h,*H)))+'\n' for h,H in forests)
(work/"forests").write_text(data)

src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using Six=array<int,6>;
using Tab=array<int,64>;
const int BAD=99;
int pc[64],ix[64],dg[12],hd[12],id[6][6],par[12],pe[12];
vector<pair<int,int>> adj[12];
vector<int> order;
struct Rect{int I,J,w;};
vector<Rect> rects[11];
struct Place{
    Six s,d;
    Tab cap;
    int lower[6][64];
    int kind;
    bool ok;
};
struct Option{unsigned char I,J,alo,ahi,w;};
vector<Option> dom[11];
void visit(int v,int p){
    par[v]=p;
    for(auto [z,e]:adj[v])if(z!=p){pe[z]=e;visit(z,v);}
    order.push_back(v);
}
void setup(Six H){
    order.clear();fill(par,par+12,-2);fill(dg,dg+12,0);
    for(auto &a:adj)a.clear();
    for(auto &r:rects)r.clear();
    int h=0;
    for(int u=0;u<6;u++)for(int j=0;j<6;j++)if(H[u]>>j&1){
        id[u][j]=h;adj[u].push_back({6+j,h});adj[6+j].push_back({u,h++});dg[u]++;dg[6+j]++;
    }
    for(int v=0;v<12;v++)if(par[v]==-2)visit(v,-1);
    for(int I=1;I<64;I++)for(int J=1;J<64;J++){
        int r=-1;
        for(int t=I;t;t&=t-1){
            int u=ix[t&-t],m=H[u]&J;
            if(m){if((m&(m-1))||r>=0){r=-2;break;}r=id[u][ix[m]];}
        }
        int w=10-pc[I]-pc[J];
        if(r>=0 && w>=0)rects[r].push_back({I,J,w});
    }
}
vector<Place> placements(int offset,int delta,Six low){
    sort(low.begin(),low.end());
    int lim[7][7][7]={};
    for(int a=0;a<=6;a++)for(int k=0;k<=6;k++)for(int z=0;z<=k;z++)
        for(int i=0;i<6;i++)lim[a][k][z]+=min(low[i],i<a?z:k);
    vector<Place> out;
    for(int i=0;i<6;i++)for(int j=(delta==1?i:0);j<(delta==1?i+1:i+1);j++){
        Place p{}; p.s[i]++;if(delta==2)p.s[j]++;
        p.kind=delta==1?1:(i==j?2:3);p.ok=true;
        for(int t=0;t<6;t++){p.d[t]=5+p.s[t]-dg[offset+t];if(p.d[t]<1||p.d[t]>6)p.ok=false;}
        for(int t=0;t<6;t++)for(int m=0;m<64;m++){
            int b=2+p.s[t];for(int z=0;z<6;z++)if(z!=t&&(m>>z&1))b=max(b,3+p.s[z]);
            p.lower[t][m]=b-pc[m];
        }
        if(p.ok){
            int sum[64]={};
            for(int m=1;m<64;m++)sum[m]=sum[m&(m-1)]+p.d[ix[m&-m]];
            if(sum[63]!=lim[0][6][6])abort();
            for(int m=0;m<64;m++){
                int a=6-pc[m];
                for(int k=1;k<64 && a>=0;k++)
                    while(a>=0 && sum[k]>lim[a][pc[k]][pc[k&~m]])a--;
                p.cap[m]=a;
            }
            if(p.cap[0]<0)p.ok=false;
        }
        out.push_back(p);
    }
    return out;
}
bool individual(Six H,const Place &T,const Place &C){
    for(int u=0;u<6;u++)for(int j=0;j<6;j++)if(H[u]>>j&1){
        int e=id[u][j];auto &D=dom[e];D.clear();
        for(auto [I,J,w]:rects[e]){
            int lo=max({0,w-T.cap[I],T.lower[u][I]});
            int hi=min({w,C.cap[J],w-C.lower[j][J]});
            if(lo<=hi)D.push_back({(unsigned char)I,(unsigned char)J,(unsigned char)lo,(unsigned char)hi,(unsigned char)w});
        }
        if(D.empty())return false;
    }
    return true;
}
bool treetest(const Place &T,const Place &C){
    Tab msg[12];
    for(int v:order){
        int budget=6-(v<6?T.d[v]:C.d[v-6]);
        Tab best;best.fill(BAD);best[0]=0;
        for(auto [z,e]:adj[v])if(par[z]==v){
            Tab next;next.fill(BAD);bool any=false;
            for(int m=0;m<64;m++)if(best[m]<=budget){
                for(int f=63^m;f;f=(f-1)&(63^m)){
                    int val=best[m]+msg[z][f];
                    if(val<=budget){next[m|f]=min(next[m|f],val);any=true;}
                }
            }
            if(!any)return false;
            best=next;
        }
        if(par[v]<0)continue;
        for(int b=1;b<64;b*=2)for(int m=0;m<64;m++)if(m&b)best[m]=min(best[m],best[m^b]);
        auto &out=msg[v];out.fill(BAD);bool any=false;
        for(auto [I,J,lo,hi,w]:dom[pe[v]]){
            int ownmask=v<6?J:I,other=v<6?I:J;
            int ownlo=v<6?w-hi:lo,ownhi=v<6?w-lo:hi;
            int mx=min(ownhi,budget-best[63^ownmask]);
            if(mx>=ownlo){out[other]=min(out[other],w-mx);any=true;}
        }
        if(!any)return false;
    }
    return true;
}
int main(int argc,char**argv){
    for(int i=1;i<64;i++){pc[i]=pc[i/2]+(i%2);if(!(i&(i-1)))ix[i]=__builtin_ctz(i);}
    ofstream pass(argv[1]);
    map<array<int,6>,array<long long,4>> stat;
    Six H;int h,fid=-1;
    while(cin>>h){
        fid++;for(int &x:H)cin>>x;setup(H);
        for(int ell=3;ell<=4;ell++){
            int delta=h-ell-6;if(delta<=0)continue;
            for(int ft=0;ft<(ell==3?1:2);ft++)for(int fc=0;fc<(ell==3?1:2);fc++){
                auto low=[&](int doubled)->Six{
                    if(ell==3)return {3,3,3,4,4,4};
                    if(doubled)return {2,3,3,4,4,4};
                    return {3,3,3,3,4,4};
                };
                auto tails=placements(0,delta,low(ft)),cols=placements(6,delta,low(fc));
                for(int ti=0;ti<(int)tails.size();ti++)for(int ci=0;ci<(int)cols.size();ci++){
                    auto &T=tails[ti],&C=cols[ci];auto &s=stat[{ell,h,ft,fc,T.kind,C.kind}];
                    s[0]++;if(!T.ok||!C.ok)continue;
                    s[1]++;if(!individual(H,T,C))continue;
                    s[2]++;if(!treetest(T,C))continue;
                    s[3]++;pass<<fid<<" "<<ell<<" "<<ft<<" "<<fc<<" "<<ti<<" "<<ci<<"\n";
                }
            }
        }
    }
    for(auto &[key,a]:stat){for(int x:key)cout<<x<<" ";cout<<": ";for(auto x:a)cout<<x<<" ";cout<<"\n";}
}
'''
(work/"sieve.cpp").write_text(src)
compiler = shutil.which("g++") or shutil.which("clang++") or "c++"
subprocess.run([compiler,"-O3","-std=c++17",str(work/"sieve.cpp"),"-o",str(work/"sieve")],check=True)
print("workspace",work,"forest classes",{h:sum(k==h for k,H in forests) for h in (10,11)},flush=True)
print("ell h Q-doubled P-doubled tail-kind head-kind : placements graphical individual disjoint-tree; kind 1=+1, 2=+2, 3=+1+1",flush=True)
subprocess.run([str(work/"sieve"),str(work/"pass")],input=data,text=True,check=True)
```
