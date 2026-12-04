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
using V=array<unsigned char,18>;
int nb[8];
int bit(int x){return __builtin_ctz(unsigned(x));}
int c2(int x){return x<2?0:x*(x-1)/2;}
int red(const A& x){
    int z=0;
    for(int a=0;a<8;++a)for(int b=0;b<a;++b)if(!(nb[a]>>b&1))z+=x[a]*x[b];
    return z;
}
struct Cut{int id;A x,to,back;};
struct Tile{int nr=0;vector<V> z;};
void run(int m,int band,int budget){
    using C=chrono::steady_clock;
    auto start=C::now();
    auto elapsed=[&](){return chrono::duration<double>(C::now()-start).count();};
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
    vector<vector<Cut>> L(n+1);
    for(int i=0;i<S;++i)if(pass[i]&&F[i]+G[i]<=slack){
        Cut c{};int p=0;c.id=i;
        for(int a=0;a<8;++a){c.x[a]=i/dx[a]%(mult[a]+1);p+=c.x[a];}
        rank[i]=L[p].size();L[p].push_back(c);
    }
    for(auto &lev:L)for(auto &u:lev)for(int a=0;a<8;++a){
        int i=u.id,d=dx[a];u.to[a]=u.back[a]=-1;
        if(u.x[a]<mult[a]&&F[i]+cost[i][a]+G[i+d]<=slack)u.to[a]=rank[i+d];
        if(u.x[a]&&F[i-d]+cost[i-d][a]+G[i]<=slack)u.back[a]=rank[i-d];
    }

    // For a pair of prefix-count vertices u,v, bound every interval word
    // labelling a u-v path belonging to an avoider. Two layers suffice.
    // Components 0..8: lower bounds for left-start paths compatible with
    // preceding type c (8 unrestricted); components 9..17: right-start.
    V absent,zero{};absent.fill(255);
    vector<Tile> last(n+1);
    long long seen=0,rejected=0;
    int maxL=0,maxR=0;
    for(int len=0;len<=n;++len){
        vector<Tile> now(n+1);
        for(int i=0;i+len<=n;++i){
            int j=i+len;
            if(abs(i+j-n)>band)continue;
            int nc=L[j].size();
            Tile &t=now[i];t.nr=nc;
            t.z.assign(size_t(L[i].size())*nc,absent);
            if(!len){
                for(int h=0;h<nc;++h)t.z[size_t(h)*nc+h]=zero;
                continue;
            }
            bool useleft=!last[i+1].z.empty(),useright=!last[i].z.empty();
            for(int h=0;h<int(L[i].size());++h){
                if((h&63)==0&&elapsed()>budget){
                    cout<<"m "<<m<<" TIME LIMIT span "<<len<<" seen "<<seen<<endl;return;
                }
                const Cut &u=L[i][h];
                for(int k=0;k<nc;++k){
                    const Cut &v=L[j][k];
                    A delta;
                    bool good=true;
                    for(int a=0;a<8;++a){delta[a]=v.x[a]-u.x[a];if(delta[a]<0){good=false;break;}}
                    if(!good)continue;
                    V lmin=absent,rmin=absent;
                    if(useleft){
                        const Tile &b=last[i+1];
                        for(int a=0;a<8;++a)if(delta[a]&&u.to[a]>=0){
                            const V &z=b.z[size_t(u.to[a])*b.nr+k];
                            if(z[0]==255)continue;
                            unsigned char take=1+z[9+a];
                            for(int c=0;c<9;++c){
                                auto x=z[c];
                                if(c==8||(nb[a]>>c&1))x=max(x,take);
                                lmin[c]=min(lmin[c],x);
                                lmin[9+c]=min(lmin[9+c],z[9+c]);
                            }
                        }
                        if(lmin[0]==255)continue;
                    }
                    if(useright){
                        const Tile &b=last[i];
                        for(int a=0;a<8;++a)if(delta[a]&&v.back[a]>=0){
                            const V &z=b.z[size_t(h)*b.nr+v.back[a]];
                            if(z[0]==255)continue;
                            unsigned char take=1+z[a];
                            for(int c=0;c<9;++c){
                                auto x=z[9+c];
                                if(c==8||(nb[a]>>c&1))x=max(x,take);
                                rmin[9+c]=min(rmin[9+c],x);
                                rmin[c]=min(rmin[c],z[c]);
                            }
                        }
                        if(rmin[0]==255)continue;
                    }
                    V z=useleft?lmin:rmin;
                    if(useleft&&useright)for(int c=0;c<18;++c)z[c]=max(z[c],rmin[c]);
                    for(int q=0;q<8;++q){
                        int a=q,b=(a+1)%8,c=(a+2)%8;
                        unsigned char total=delta[a]+delta[b]+delta[c];
                        z[8]=max(z[8],total);z[17]=max(z[17],total);
                        for(int d=0;d<8;++d){
                            unsigned char t=(nb[d]>>a&1)*delta[a]+(nb[d]>>b&1)*delta[b]+(nb[d]>>c&1)*delta[c];
                            z[d]=max(z[d],t);z[9+d]=max(z[9+d],t);
                        }
                    }
                    ++seen;maxL=max(maxL,int(z[8]));maxR=max(maxR,int(z[17]));
                    if(z[8]>=ell||z[17]>ell){++rejected;continue;}
                    t.z[size_t(h)*nc+k]=z;
                }
            }
        }
        last.swap(now);
    }
    const V &v=last[0].z[0];
    cout<<"m "<<m<<" band "<<band<<" processed intervals "<<seen
        <<" rejected by path length "<<rejected<<" peak L/R "<<maxL<<"/"<<maxR;
    if(v[0]==255)cout<<" EXCLUDED";
    else cout<<" surviving root lower bounds "<<int(v[8])<<"/"<<int(v[17]);
    cout<<" seconds "<<elapsed()<<endl;
}
int main(){
    for(int a=0;a<8;++a)for(int b=0;b<8;++b){
        int d=(a-b+8)%8;if(d<3||d>5)nb[a]|=1<<b;
    }
    run(6,33,45);run(7,7,100);run(8,3,118);
}
'''
with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d)/"intervals")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-x","c++","-","-std=c++17","-O3","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
