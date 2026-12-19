```python
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using A=array<int,8>;
using V=array<unsigned char,16>;
using Clock=chrono::steady_clock;
int nb[8],tri[8];
int bit(int x){return __builtin_ctz(unsigned(x));}
int c2(int x){return x<2?0:x*(x-1)/2;}
int red(const A& x){
    int z=0;
    for(int a=0;a<8;++a)for(int b=0;b<a;++b)
        if(!(nb[a]>>b&1))z+=x[a]*x[b];
    return z;
}
struct Cut{
    int id;
    A x,go,back;
    array<unsigned char,256> sum;
};
void run(int m,int seconds){
    auto start=Clock::now();
    auto sec=[&](){return chrono::duration<double>(Clock::now()-start).count();};
    int n=5*m+3,ell=2*m+2,slack=5*m*m+5*m+2-c2(3*m+3);
    A mult,dx;
    int S=1;
    for(int a=0;a<8;++a){
        mult[a]=(a==0||a==3||a==6)?1:m;dx[a]=S;S*=mult[a]+1;
    }
    vector<unsigned char> pass(S);
    vector<array<signed char,8>> cost(S);
    vector<int> F(S,99),G(S,99),rank(S,-1);
    for(int id=0;id<S;++id){
        A x,y,dl={},dr={};int p=0;
        for(int a=0;a<8;++a){x[a]=id/dx[a]%(mult[a]+1);p+=x[a];y[a]=mult[a]-x[a];}
        if(x[6]>x[0])continue;
        if(max(0,red(x)-c2(min(n-2*m,p-m)))+
           max(0,red(y)-c2(min(n-2*m,n-p-m)))>slack)continue;
        int sz[256]={};bool ok=true;
        for(int u=1;u<256;++u)sz[u]=sz[u&(u-1)]+x[bit(u)];
        for(int u=1;u<256&&ok;++u)if(sz[u]>m){
            int z=0;for(int b=0;b<8;++b)z+=y[b]*max(0,sz[u&nb[b]]-m);
            if(z>m*(sz[u]-m))ok=false;
        }
        if(!ok)continue;
        pass[id]=1;
        for(int a=0;a<8;++a)for(int b=0;b<8;++b)if(nb[a]>>b&1){
            dl[a]+=x[b];dr[a]+=y[b];
        }
        for(int a=0;a<8;++a)if(y[a]){
            int rl=0,cl=0,rc=min({m,p,n-1-p}),cc=min({m,p,n-p});
            for(int s=1;s<=m;++s){
                int ra=0,ca=0;
                for(int b=0;b<8;++b)if(nb[a]>>b&1){
                    if(dl[b]>=s)ra+=y[b]-(b==a);
                    if(dr[b]-1>=s-1)ca+=x[b];
                }
                rl=max(rl,rc-s+1-ra);cl=max(cl,cc-s+1-ca);
            }
            cost[id][a]=rl+cl;
        }else cost[id][a]=-1;
    }
    F[0]=G.back()=0;
    for(int i=0;i<S;++i)if(pass[i]&&F[i]<=slack)
        for(int a=0;a<8;++a)if(cost[i][a]>=0&&pass[i+dx[a]])
            F[i+dx[a]]=min(F[i+dx[a]],F[i]+cost[i][a]);
    for(int i=S-2;i>=0;--i)if(pass[i])
        for(int a=0;a<8;++a)if(cost[i][a]>=0)
            G[i]=min(G[i],G[i+dx[a]]+cost[i][a]);
    vector<vector<Cut>> layer(n+1);
    for(int i=0;i<S;++i)if(pass[i]&&F[i]+G[i]<=slack){
        Cut c{};int p=0;c.id=i;
        for(int a=0;a<8;++a){c.x[a]=i/dx[a]%(mult[a]+1);p+=c.x[a];}
        for(int u=1;u<256;++u)c.sum[u]=c.sum[u&(u-1)]+c.x[bit(u)];
        rank[i]=layer[p].size();layer[p].push_back(c);
    }
    for(auto &lev:layer)for(auto &c:lev)for(int a=0;a<8;++a){
        int i=c.id,d=dx[a];c.go[a]=c.back[a]=-1;
        if(c.x[a]<mult[a]&&F[i]+cost[i][a]+G[i+d]<=slack)c.go[a]=rank[i+d];
        if(c.x[a]&&F[i-d]+cost[i-d][a]+G[i]<=slack)c.back[a]=rank[i-d];
    }

    // List all inclusion-maximal type bicliques. Left and right supports
    // may overlap: the corresponding vertices lie in disjoint word segments.
    vector<pair<int,int>> bic;
    for(int u=1;u<256;++u){
        int v=255;for(int a=0;a<8;++a)if(u>>a&1)v&=nb[a];
        if(!v)continue;
        int z=255;for(int b=0;b<8;++b)if(v>>b&1)z&=nb[b];
        if(z==u)bic.push_back({u,v});
    }
    A totQ={};int all[256]={};
    for(int u=1;u<256;++u)all[u]=all[u&(u-1)]+mult[bit(u)];
    vector<V> dp(1,V{});
    long long seen=0,bad=0;
    int i=0,j=n;
    cout<<"m "<<m<<" bicliques "<<bic.size()<<" beginning two-ended lattice"<<endl;
    for(int d=0;d<n;++d){
        bool left=(d%2==0);
        int I=i+left,J=j-!left;
        int nr=layer[j].size(),nr2=layer[J].size();
        V absent;absent.fill(255);
        vector<V> next(size_t(layer[I].size())*nr2,absent);
        long long active=0,arcs=0;
        for(int li=0;li<(int)layer[i].size();++li){
            if((li&31)==0&&sec()>seconds){
                cout<<"m "<<m<<" TIME LIMIT depth "<<d<<" seen "<<seen<<endl;return;
            }
            auto &l=layer[i][li];
            for(int ri=0;ri<nr;++ri){
                V v=dp[size_t(li)*nr+ri];
                if(v[0]==255)continue;
                auto &r=layer[j][ri];
                ++active;++seen;
                // v[a] is a guaranteed even-length outer path ending
                // on the right, blue to a.  v[a+8] is the odd-length
                // analogue ending on the left. At a merge take minima.
                for(auto [u,b]:bic){
                    int X=l.sum[u],Y=all[b]-r.sum[b];
                    if(!X&&!Y)continue;
                    for(int a=0;a<8;++a){
                        int mask=b&nb[a];
                        int e=2*min(X,all[mask]-r.sum[mask]);
                        int z=l.sum[u&nb[a]];
                        int o=z?1+2*min(Y,z-1):0;
                        if(e>v[a])v[a]=e;
                        if(o>v[a+8])v[a+8]=o;
                    }
                }
                bool fail=false;
                int qmax[8]={};
                for(int t=0;t<8&&!fail;++t){
                    int Q=tri[t],q=r.sum[Q]-l.sum[Q];
                    if(!q)continue;
                    // If a middle clique letter a is at projected rank k
                    // (one-based), v[a]+q-k+1 and v[8+a]+k are attainable.
                    // Test interval feasibility for all copies via Hall.
                    int aa[3],lo[3],hi[3],cnt[3],k=0;
                    for(int h=0;h<3;++h){
                        int a=(t+h)%8,z=r.x[a]-l.x[a];if(!z)continue;
                        aa[k]=a;cnt[k]=z;qmax[a]=max(qmax[a],q);
                        lo[k]=max(1,int(v[a])+q+2-ell);
                        hi[k]=min(q,ell-1-int(v[8+a]));
                        if(hi[k]-lo[k]+1<z){fail=true;break;}
                        ++k;
                    }
                    // Hall for unit jobs with interval domains: only
                    // intervals starting at a release and ending at a deadline matter.
                    for(int h=0;h<k&&!fail;++h)for(int z=0;z<k;++z)if(lo[h]<=hi[z]){
                        int jobs=0;
                        for(int f=0;f<k;++f)if(lo[f]>=lo[h]&&hi[f]<=hi[z])jobs+=cnt[f];
                        if(jobs>hi[z]-lo[h]+1){fail=true;break;}
                    }
                }
                if(fail){++bad;continue;}
                for(int a=0;a<8;++a)if(l.x[a]<r.x[a]){
                    int l2=left?l.go[a]:li,r2=left?ri:r.back[a];
                    if(l2<0||r2<0)continue;
                    if(int(v[a+(left?0:8)])+qmax[a]>=ell)continue;
                    V w=v;
                    int s=v[a+(left?0:8)];
                    if(left||s)for(int b=0;b<8;++b)if(nb[a]>>b&1){
                        int k=b+(left?8:0);if(s+1>w[k])w[k]=s+1;
                    }
                    V &dest=next[size_t(l2)*nr2+r2];
                    for(int h=0;h<16;++h)dest[h]=min(dest[h],w[h]);
                    ++arcs;
                }
            }
        }
        if(d%4==0||!arcs||d+1==n)
            cout<<"m "<<m<<" depth "<<d<<" reached "<<active<<" feasible arcs "<<arcs
                <<" cumulative clique rejects "<<bad<<" seconds "<<sec()<<endl;
        if(!arcs){cout<<"m "<<m<<" EXCLUDED by merged outward bounds"<<endl;return;}
        dp.swap(next);i=I;j=J;
    }
    cout<<"m "<<m<<" relaxation survives; total states visited "<<seen<<endl;
}
int main(){
    for(int a=0;a<8;++a){
        for(int b=0;b<8;++b){int d=(a-b+8)%8;if(d<3||d>5)nb[a]|=1<<b;}
        for(int h=0;h<3;++h)tri[a]|=1<<((a+h)%8);
    }
    run(6,35);run(7,90);run(8,135);
}
'''
with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d)/"paired")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-x","c++","-","-std=c++17","-O3","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
