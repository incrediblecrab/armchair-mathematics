```python
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

# Exhaust the s=26 profile with doubles 02,03,12,13,23 for zero AND one
# spare edge beyond 85+e_B(D). A double's red zones in its two incident
# singleton groups have sizes p,q >=1. Their rectangle is forced blue;
# the cost above 85 is (p-1)(q-1), summed over the five doubles.
#
# Fix all double-to-ordinary edges before completing the ordinary graph.
# For each red triple of doubles, their common red zones in any two blocks
# must be blue-joined. For a red pair of doubles with intersecting supports,
# the two nonshared endpoint zones must be blue-joined (the fourth root
# witnesses necessity). These joins are sufficient too: any other choice
# of three blocks contains a full support. This computes the exact minimum
# ordinary blue graph, not six independently chosen pair catalogues.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=unsigned; using L=long long; using G25=array<U,25>;
U b(int i){return 1u<<i;}
int pc(U x){return __builtin_popcount(x);}
int ct(U x){return __builtin_ctz(x);}
constexpr U ALL=(1u<<25)-1;
const int A[5]={0,0,1,1,2}, B[5]={2,3,2,3,3};
int lab[4][4],di[5][5],D[5],dm,lim,E,weight,tagG,tagZ;
bool redD[32],blueD[32];
vector<int> req[4][4];
struct T{array<unsigned char,32> z{};bool bad=false;};
vector<T> pool[4][6]; // last index 5 = no marked nonincident blue edge
vector<const T*> dom[4];
int ptype[4];
struct Link {signed char cost=-1,extra=-1;};
vector<Link> tab[4][4];
struct BR{vector<unsigned long long> w[2];};
vector<BR> adj[4][4];
G25 G;
void edge(int x,int y){G[x]|=b(y);G[y]|=b(x);}
bool clique(U p,int k,bool blue){
    if(!k)return true;
    while(pc(p)>=k){int x=ct(p);p&=p-1;if(clique(p&(blue?G[x]:~G[x]),k-1,blue))return true;}
    return false;
}
bool low4(U p,int k,int room){
    if(room<0)return false;if(!k)return true;
    while(pc(p)>=k){int x=ct(p);p&=p-1;if(low4(p&~G[x],k-1,room-(pc(G[x])-6)))return true;}
    return false;
}
void types(int g,int n,int from,array<int,4>&sing){
    if(n<4){
        int inc=0;for(int z=0;z<5;++z)if(A[z]==g||B[z]==g)inc|=b(z);
        for(int x=from;x<32;++x)if(!(x&~inc)){sing[n]=x;types(g,n+1,x,sing);}
        return;
    }
    T u;u.z[0]=31;
    for(int z=0;z<5;++z){
        int x=0;
        if(g==A[z]||g==B[z]){
            for(int j=0;j<4;++j)if(sing[j]&b(z))x|=b(j);
            if(!x)return;
        }else x=31;
        u.z[b(z)]=x;
    }
    auto finish=[](T v){
        for(int c=1;c<32;++c)if(c&(c-1))v.z[c]=v.z[c&-c]&v.z[c&(c-1)];
        return v;
    };
    pool[g][5].push_back(finish(u));
    for(int z=0;z<5;++z)if(A[z]!=g&&B[z]!=g)
        for(int j=0;j<4;++j)if(j==0||sing[j]!=sing[j-1]){
            T v=u;v.z[b(z)]^=b(j);pool[g][z].push_back(finish(v));
        }
}
Link link(int i,int j,const T&x,const T&y,int cap){
    int z=lab[i][j],p=z<0?0:x.z[b(z)],q=z<0?0:y.z[b(z)];
    int cost=z<0?0:(pc(p)-1)*(pc(q)-1);
    if(cost>cap)return {};
    if(z>=0&&10-pc(p)-pc(q)+pc(D[z])+(tagZ==z)<6)return {};
    int extra=-1;
    for(int c:req[i][j]){
        int l=x.z[c],r=y.z[c];if(!l||!r)continue;
        if((l|r)&16)return {};
        int out=pc(l)*pc(r)-pc(l&p)*pc(r&q);
        if(!out)continue;
        if(out>1||cost==cap)return {};
        int u=(l&~p)?ct(l&~p):ct(l);
        int v=(p&b(u))?ct(r&~q):ct(r);
        int e=4*u+v;
        if(extra>=0&&extra!=e)return {};
        extra=e;
    }
    return {static_cast<signed char>(cost+(extra>=0)),static_cast<signed char>(extra)};
}

struct Stats{L raw=0,baseK6=0,tested=0,k6=0,low=0,star=0,noord=0,unknown=0,nodes=0;} st;
int ord[25];U pre[25],shared[25],tw[25];int nodes,allowance;
bool aborted;
bool order(int n,U used,U r1,U r3,U blocked,int di,int dout,U near,U elig){
    if(++nodes>allowance){aborted=true;return false;}
    if(n==25)return true;
    U opts=ALL^used;
    while(opts&&!aborted){
        int v=ct(opts);U vv=b(v);opts&=~(vv|tw[v]);
        U fut=ALL^(used|vv),N=G[v]&used,r2=N&r1,bk=blocked,early=N;
        if(early){int i=0;while(!(early&b(ord[i])))++i;early^=b(ord[i]);}
        if(early&blocked)continue;
        int loss=di+(n>=2&&!r2);if(loss>90-E)continue;
        if(r2){
            int t=n-1;while(!(r2&b(ord[t])))--t;
            bk|=N&pre[ord[t]];r2^=b(ord[t]);
        }
        U last=r2&r3;
        if(last&&((last&(last-1))||(N&pre[ct(last)])))continue;
        loss+=(n>=4&&!last);if(loss>90-E)continue;
        U share=G[v]&near;
        int ol=dout+(n>=1&&!N)+(n>=1&&n<=23&&!(share&fut));
        if(ol>90-E)continue;
        U s=0;
        for(U q=early;q;q&=q-1){int x=ct(q);if(shared[x]&fut)s|=b(x);}
        ol+=(n>=2&&n<=23&&!s);if(ol>90-E)continue;
        if(s){int i=0;while(!(s&b(ord[i])))++i;s^=b(ord[i]);}
        if(s&r1)continue;
        ol+=pc(elig&N&~(r1|s))+(n>=2&&n<=22&&!(G[v]&fut));
        if(ol>90-E)continue;
        ord[n]=v;pre[v]=used;shared[v]=share;
        if(order(n+1,used|vv,r1|N,r3|r2,bk,loss,ol,near|G[v],
                 elig|((n>=2&&n<=22)?vv:0)))return true;
    }
    return false;
}
void witness(){
    int rc=0,ap=0,eb=0;
    for(U row:G)eb+=pc(row);assert(eb==2*E);
    for(U t=31;t<b(25);){
        bool red=true;for(U p=t;p;p&=p-1)if(G[ct(p)]&t)red=false;rc+=red;
        U l=t&-t,z=t+l;t=z|(((z^t)>>2)/l);
    }
    for(U t=63;t<b(25);){
        int x[6],i=0;for(U p=t;p;p&=p-1)x[i++]=ord[ct(p)];
        ap+=bool(G[x[0]]&b(x[5]))&&bool(G[x[1]]&b(x[5]))&&bool(G[x[1]]&b(x[4]))&&
            bool(G[x[2]]&b(x[4]))&&bool(G[x[2]]&b(x[3]));
        U l=t&-t,z=t+l;t=z|(((z^t)>>2)/l);
    }
    assert(rc==0&&ap==0);
    printf("VERIFIED E=%d redK5=%d/53130 blueAP6=%d/177100 ordered blue rows (hex):",E,rc,ap);
    for(int i=0;i<25;++i){U m=0;for(int j=0;j<25;++j)if(G[ord[i]]&b(ord[j]))m|=b(j);printf(" %x",m);}
    puts("");fflush(stdout);exit(0);
}
void test(bool alreadyK6free){
    st.tested+=weight;
    if(!alreadyK6free&&clique(ALL,6,true)){st.k6+=weight;return;}
    if(low4(ALL,4,1)){st.low+=weight;return;}
    U six=0;for(int i=0;i<25;++i){assert(pc(G[i])>=6);if(pc(G[i])==6)six|=b(i);}
    for(U p=six;p;p&=p-1)if(!(G[ct(p)]&six)){st.star+=weight;return;}
    if(st.nodes>=30000000){st.unknown+=weight;return;}
    for(int i=0;i<25;++i){
        tw[i]=0;for(int j=i+1;j<25;++j)if(!((G[i]^G[j])&~(b(i)|b(j))))tw[i]|=b(j);
    }
    nodes=0;aborted=false;allowance=150000;
    if(order(0,0,0,0,0,0,0,0,0))witness();
    st.nodes+=nodes;
    if(aborted)st.unknown+=weight;else st.noord+=weight;
}
void complete(int spare){
    st.raw+=weight;
    G.fill(0);
    for(int g=0;g<4;++g){
        auto&t=*dom[g][ptype[g]];
        for(int i=0;i<5;++i){
            for(int j=0;j<i;++j)edge(5*g+i,5*g+j);
            for(int z=0;z<5;++z)if(!(t.z[b(z)]&b(i)))edge(5*g+i,20+z);
        }
    }
    for(int z=0;z<5;++z){
        for(U p=D[z]&(b(z)-1);p;p&=p-1)edge(20+z,20+ct(p));
        int g=A[z],h=B[z];auto&x=*dom[g][ptype[g]];auto&y=*dom[h][ptype[h]];
        for(U p=x.z[b(z)];p;p&=p-1)for(U q=y.z[b(z)];q;q&=q-1)edge(5*g+ct(p),5*h+ct(q));
    }
    for(int g=0;g<4;++g)for(int h=g+1;h<4;++h){
        int ex=tab[g][h][ptype[g]*dom[h].size()+ptype[h]].extra;
        if(ex>=0)edge(5*g+ex/4,5*h+ex%4);
    }
    int sum=0;for(U row:G)sum+=pc(row);assert(sum==2*(E-spare));
    if(st.raw<=1000)assert(!clique(ALL,5,false));
    if(clique(ALL,6,true)){st.baseK6+=weight;return;}
    if(!spare){test(true);return;}
    assert(spare==1);
    for(int g=0;g<4;++g)for(int h=g+1;h<4;++h)
        for(int i=0;i<4;++i)for(int j=0;j<4;++j){
            int u=5*g+i,v=5*h+j;if(G[u]&b(v))continue;
            edge(u,v);test(false);G[u]^=b(v);G[v]^=b(u);
        }
}
void run(){
    int cap=lim-(tagG>=0);assert(cap>=0&&cap<=1);
    for(int i=0;i<4;++i){
        dom[i].clear();
        for(auto&t:pool[i][i==tagG?tagZ:5]){
            bool ok=true;
            for(int c=1;c<32&&ok;++c){
                if(redD[c]&&pc(c)==4&&t.z[c])ok=false;
                // Skip this acceleration in the equality branch to reproduce
                // its previous red-only counts before testing every blue K6.
                if(lim&&blueD[c]&&pc(c)>=2){
                    int common=31;for(U p=c;p;p&=p-1)common&=~t.z[b(ct(p))];
                    if(pc(common)+pc(c)>=6)ok=false;
                }
            }
            if(ok)dom[i].push_back(&t);
        }
        if(dom[i].empty())return;
    }
    int n[4];for(int i=0;i<4;++i)n[i]=dom[i].size();
    int words=(n[3]+63)/64;
    for(int i=0;i<4;++i)for(int j=i+1;j<4;++j){
        auto&v=tab[i][j];v.resize(n[i]*n[j]);
        if(j==3){
            adj[i][j].assign(n[i],BR{});
            for(auto&r:adj[i][j])for(auto&w:r.w)w.assign(words,0);
        }
        bool any=false;
        for(int x=0;x<n[i];++x)for(int y=0;y<n[j];++y){
            Link l=link(i,j,*dom[i][x],*dom[j][y],cap);v[x*n[j]+y]=l;
            if(l.cost>=0){any=true;if(j==3)adj[i][j][x].w[int(l.cost)][y/64]|=1ull<<(y%64);}
        }
        if(!any)return;
    }
    for(int i=0;i<n[0];++i)for(int j=0;j<n[1];++j){
        int h=tab[0][1][i*n[1]+j].cost;if(h<0)continue;
        auto&x=adj[0][3][i];auto&y=adj[1][3][j];
        for(int k=0;k<n[2];++k){
            int u=tab[0][2][i*n[2]+k].cost,v=tab[1][2][j*n[2]+k].cost;
            int rem=cap-h-u-v;if(u<0||v<0||rem<0)continue;
            auto&z=adj[2][3][k];ptype[0]=i;ptype[1]=j;ptype[2]=k;
            for(int m=0;m<words;++m){
                auto xy=x.w[0][m]&y.w[0][m];
                auto zero=xy&z.w[0][m];
                for(auto p=zero;p;p&=p-1){ptype[3]=64*m+__builtin_ctzll(p);complete(rem);}
                if(rem){
                    auto one=(xy&z.w[1][m])|(((x.w[1][m]&y.w[0][m])|(x.w[0][m]&y.w[1][m]))&z.w[0][m]);
                    for(auto p=one;p;p&=p-1){ptype[3]=64*m+__builtin_ctzll(p);complete(0);}
                }
            }
        }
    }
}
int main(){
    for(auto&v:lab)fill(v,v+4,-1);
    for(int z=0;z<5;++z)lab[A[z]][B[z]]=lab[B[z]][A[z]]=z;
    int k=0;for(int i=0;i<5;++i)for(int j=i+1;j<5;++j)di[i][j]=di[j][i]=k++;
    for(int i=0;i<4;++i){array<int,4>x{};types(i,0,0,x);}
    for(auto [ne,sl]:vector<pair<int,int>>{{4,0},{5,0},{3,1},{4,1}}){
        E=85+ne+sl;lim=sl;st=Stats{};int jobs=0;
        for(dm=0;dm<1024;++dm)if(pc(dm)==ne){
            vector<int>orbit;
            for(int i=0;i<2;++i)for(int j=0;j<2;++j){
                int f[]={i,1-i,2+j,3-j},zp[5],m=0;
                for(int z=0;z<5;++z)zp[z]=lab[f[A[z]]][f[B[z]]];
                for(int u=0;u<5;++u)for(int v=u+1;v<5;++v)
                    if(dm&b(di[u][v]))m|=b(di[zp[u]][zp[v]]);
                orbit.push_back(m);
            }
            sort(orbit.begin(),orbit.end());orbit.erase(unique(orbit.begin(),orbit.end()),orbit.end());
            if(dm!=orbit[0])continue;
            weight=orbit.size();++jobs;
            for(int i=0;i<5;++i){
                D[i]=0;for(int j=0;j<5;++j)if(i!=j&&(dm&b(di[i][j])))D[i]|=b(j);
            }
            for(int c=0;c<32;++c){
                redD[c]=blueD[c]=true;
                for(U q=c;q;q&=q-1){
                    int x=ct(q);if(D[x]&c)redD[c]=false;if(c&~(D[x]|b(x)))blueD[c]=false;
                }
            }
            for(auto&v:req)for(auto&r:v)r.clear();
            for(int c=0;c<32;++c)if(redD[c]){
                if(pc(c)==3)for(int i=0;i<4;++i)for(int j=i+1;j<4;++j)req[i][j].push_back(c);
                if(pc(c)==2){
                    int x=ct(c),y=ct(c&(c-1)),I=b(A[x])|b(B[x]),J=b(A[y])|b(B[y]);
                    if(I&J){int i=ct(I&~J),j=ct(J&~I);req[min(i,j)][max(i,j)].push_back(c);}
                }
            }
            tagG=tagZ=-1;run();
            if(sl)for(int g=0;g<4;++g)for(int z=0;z<5;++z)if(A[z]!=g&&B[z]!=g){
                tagG=g;tagZ=z;run();
            }
        }
        printf("E=%d double-blue=%d spare=%d double-graph orbits=%d; minimum-graph records=%lld already-blueK6=%lld; "
               "budget-exact extensions examined=%lld added-blueK6=%lld smaller-anchor=%lld invalid-six-star=%lld "
               "no-common-order=%lld order-UNKNOWN=%lld prefix visits=%lld\n",
               E,ne,sl,jobs,st.raw,st.baseK6,st.tested,st.k6,st.low,st.star,st.noord,st.unknown,st.nodes);
        fflush(stdout);
        if(!sl)assert(st.raw==(ne==4?3486:49552));
    }
}
'''
with TemporaryDirectory(prefix="anchor_rectangle_slack_") as tmp:
    p=Path(tmp)
    (p/"search.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "c++","-O3","-std=c++17","search.cpp","-o","search"],cwd=p,check=True)
    subprocess.run([str(p/"search")],cwd=p,check=True,timeout=270)
```
