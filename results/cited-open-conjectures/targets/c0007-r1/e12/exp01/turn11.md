```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil, subprocess

# The s=26 profile with NO forced 12-set has one double on each edge
# of K4 minus 01.  Let p,q be the numbers of red singletons seen by a
# double in its two incident groups. Both are positive (no blue K6).
# The p*q cross edges between those red sets are forced blue. The
# residual cost of this pair is 8-p-q+p*q = 7+(p-1)(q-1).
# Therefore at E=89,90 there can be at most 4,5 blue double-double
# edges. Test the ENTIRE equality branch at each budget. In this branch
# all nonincident double-single edges are red, all intergroup blue edges
# are exactly the forced rectangles, and min(p,q)=1 on every pair.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <vector>
using namespace std;
using U=unsigned;
using LL=long long;
int pc(U x){return __builtin_popcount(x);}
int ct(U x){return __builtin_ctz(x);}
U bit(int i){return 1u<<i;}
constexpr U ALL=(1u<<25)-1;
int a[]={0,0,1,1,2},b[]={2,3,2,3,3},label[4][4],didx[5][5];
int deg[5],nbD[5],dm,lim,E;
bool redD[32];
struct Type{array<int,5> zone;};
vector<Type> ty[4];vector<int> dom[4];
vector<pair<int,int>> tests[4][4]; // two masks of doubles whose red zones must be completely blue-joined
void types(int g,int n,int from,array<int,4>&sing){
    if(n==4){
        Type t{};for(int z=0;z<5;++z){
            if(a[z]!=g&&b[z]!=g)t.zone[z]=31; // includes root at local index 4
            else{
                for(int u=0;u<4;++u)if(sing[u]&bit(z))t.zone[z]|=bit(u);
                if(!t.zone[z])return;
            }
        }
        ty[g].push_back(t);return;
    }
    int inc=0;for(int z=0;z<5;++z)if(g==a[z]||g==b[z])inc|=bit(z);
    for(int m=from;m<32;++m)if(!(m&~inc)){
        sing[n]=m;types(g,n+1,m,sing);
    }
}
int zone(const Type&t,int c){
    int x=31;for(U p=c;p;p&=p-1)x&=t.zone[ct(p)];return x;
}
struct Bits{
    array<unsigned long long,6> w{};
    void set(int i){w[i/64]|=1ull<<(i%64);}
};
vector<Bits> ok[4][4];
int ptype[4];
U G[25],pre[25],shared[25],twins[25];int ord[25];
void edge(int x,int y){G[x]|=bit(y);G[y]|=bit(x);}
void build(){
    fill(G,G+25,0);
    for(int g=0;g<4;++g){
        for(int i=0;i<5;++i)for(int j=0;j<i;++j)edge(5*g+i,5*g+j);
        for(int z=0;z<5;++z)for(int j=0;j<5;++j)
            if(!(ty[g][ptype[g]].zone[z]&bit(j)))edge(20+z,5*g+j);
    }
    for(int z=0;z<5;++z){
        for(U u=ty[a[z]][ptype[a[z]]].zone[z];u;u&=u-1)
            for(U v=ty[b[z]][ptype[b[z]]].zone[z];v;v&=v-1)
                edge(5*a[z]+ct(u),5*b[z]+ct(v));
        for(U p=nbD[z]&(bit(z)-1);p;p&=p-1)edge(20+z,20+ct(p));
    }
    int e=0;for(U row:G)e+=pc(row);assert(e==2*E);
}
bool cl(U p,int k,bool blue){
    if(!k)return true;
    while(pc(p)>=k){int v=ct(p);p&=p-1;if(cl(p&(blue?G[v]:~G[v]),k-1,blue))return true;}
    return false;
}
bool low4(U p,int k,int room){
    if(room<0)return false;if(!k)return true;
    while(pc(p)>=k){int v=ct(p);p&=p-1;if(low4(p&~G[v],k-1,room-(pc(G[v])-6)))return true;}
    return false;
}
LL nodes,exam,blue6,badmin,badstar,noorder,unknown,verified;
bool stopped;
bool order(int n,U used,U rows1,U rows3,U blocked,int di,int dout,U near,U eligible4){
    if(++nodes>150000){stopped=true;return false;}
    if(n==25)return true;
    U opts=ALL^used;
    while(opts&&!stopped){
        int v=ct(opts);U vv=bit(v);opts&=~(vv|twins[v]);
        U fut=ALL^(used|vv),N=G[v]&used,r2=N&rows1,nbk=blocked,early=N;
        if(early){int i=0;while(!(early&bit(ord[i])))++i;early^=bit(ord[i]);}
        if(early&blocked)continue;
        int loss=di+(n>=2&&!r2);if(loss>90-E)continue;
        if(r2){
            int t=n-1;while(!(r2&bit(ord[t])))--t;
            nbk|=N&pre[ord[t]];r2^=bit(ord[t]);
        }
        U last=r2&rows3;
        if(last&&((last&(last-1))||(N&pre[ct(last)])))continue;
        loss+=(n>=4&&!last);if(loss>90-E)continue;
        U share=G[v]&near;
        int ol=dout+(n>=1&&!N)+(n>=1&&n<=23&&!(share&fut));
        if(ol>90-E)continue;
        U survive=0;
        for(U q=early;q;q&=q-1){int x=ct(q);if(shared[x]&fut)survive|=bit(x);}
        ol+=(n>=2&&n<=23&&!survive);if(ol>90-E)continue;
        if(survive){int i=0;while(!(survive&bit(ord[i])))++i;survive^=bit(ord[i]);}
        if(survive&rows1)continue;
        ol+=pc(eligible4&N&~(rows1|survive))+(n>=2&&n<=22&&!(G[v]&fut));
        if(ol>90-E)continue;
        U u=used|vv,x1=rows1|N,x3=rows3|r2;
        ord[n]=v;pre[v]=used;shared[v]=share;
        int dead=0;
        for(U q=u&~x3;q;q&=q-1){
            int x=ct(q),rank=pc(pre[x]),need=(rank<24&&!(x1&bit(x)))+(rank<22);
            int raw=pc(G[x]&fut),over=pc(shared[x]&fut);
            dead+=max(0,need-raw);
            if(n>=3)dead+=max(0,min(need,raw)-over);
            if(dead+loss>90-E)break;
        }
        if(dead+loss>90-E)continue;
        if(order(n+1,u,x1,x3,nbk,loss,ol,near|G[v],eligible4|((n>=2&&n<=22)?vv:0)))return true;
    }
    return false;
}
void sample(){
    ++exam;build();
    assert(!cl(ALL,5,false));
    if(cl(ALL,6,true)){++blue6;return;}
    if(low4(ALL,4,1)){++badmin;return;}
    U six=0;for(int i=0;i<25;++i)if(pc(G[i])==6)six|=bit(i);
    for(U p=six;p;p&=p-1)if(!(G[ct(p)]&six)){++badstar;return;}
    for(int i=0;i<25;++i){
        twins[i]=0;for(int j=i+1;j<25;++j)if(!((G[i]^G[j])&~(bit(i)|bit(j))))twins[i]|=bit(j);
    }
    nodes=0;stopped=false;
    if(!order(0,0,0,0,0,0,0,0,0)){if(stopped)++unknown;else ++noorder;return;}
    int rc=0,ap=0;
    for(U t=31;t<bit(25);){
        bool red=true;for(U q=t;q;q&=q-1)if(G[ct(q)]&t)red=false;rc+=red;
        U l=t&-t,z=t+l;t=z|(((z^t)>>2)/l);
    }
    for(U t=63;t<bit(25);){
        int x[6],i=0;for(U q=t;q;q&=q-1)x[i++]=ord[ct(q)];
        ap+=bool(G[x[0]]&bit(x[5]))&&bool(G[x[1]]&bit(x[5]))&&bool(G[x[1]]&bit(x[4]))&&
            bool(G[x[2]]&bit(x[4]))&&bool(G[x[2]]&bit(x[3]));
        U l=t&-t,z=t+l;t=z|(((z^t)>>2)/l);
    }
    assert(!rc&&!ap);++verified;
    printf("VERIFIED colouring E=%d redK5=%d blueAP6=%d ordered blue adjacency rows (hex):",E,rc,ap);
    for(int i=0;i<25;++i){U m=0;for(int j=0;j<25;++j)if(G[ord[i]]&bit(ord[j]))m|=bit(j);printf(" %x",m);}
    puts("");fflush(stdout);exit(0);
}
bool compatible(int i,int j,const Type&x,const Type&y){
    int z=label[i][j],u=z<0?0:x.zone[z],v=z<0?0:y.zone[z];
    if(z>=0&&(min(pc(u),pc(v))!=1||10-pc(u)-pc(v)+deg[z]<6))return false;
    for(auto [c,d]:tests[i][j]){
        int l=zone(x,c),r=zone(y,d);
        if(l&&r&&((l&~u)||(r&~v)))return false;
    }
    return true;
}
void req(int i,int j,int c,int d){if(i>j){swap(i,j);swap(c,d);}tests[i][j].emplace_back(c,d);}

LL run(){
    for(int i=0;i<5;++i){nbD[i]=deg[i]=0;for(int j=0;j<5;++j)
        if(i!=j&&(dm&bit(didx[i][j])))nbD[i]|=bit(j);deg[i]=pc(nbD[i]);}
    for(int c=0;c<32;++c){redD[c]=true;for(U p=c;p;p&=p-1)if(nbD[ct(p)]&c)redD[c]=false;}
    for(int i=0;i<4;++i){
        dom[i].clear();for(int j=i+1;j<4;++j)tests[i][j].clear();
        for(int t=0;t<(int)ty[i].size();++t){
            bool good=true;for(int c=0;c<32;++c)if(pc(c)==4&&redD[c]&&zone(ty[i][t],c))good=false;
            if(good)dom[i].push_back(t);
        }
    }
    for(int c=0;c<32;++c)if(redD[c]){
        if(pc(c)==3)for(int i=0;i<4;++i)for(int j=i+1;j<4;++j)req(i,j,c,c);
        if(pc(c)==2){
            int x=ct(c),y=ct(c^bit(x));
            // Disjoint supports cover all four blocks by two forced rectangles.
            // If supports meet, the complementary root is a common red
            // neighbour. The two nonshared endpoint red zones must be blue-joined.
            int I=bit(a[x])|bit(b[x]),J=bit(a[y])|bit(b[y]);
            if(I&J)req(ct(I&~J),ct(J&~I),c,c);
        }
    }
    for(int i=0;i<4;++i)for(int j=i+1;j<4;++j){
        ok[i][j].assign(ty[i].size(),Bits{});
        for(int t:dom[i])for(int u:dom[j])if(compatible(i,j,ty[i][t],ty[j][u]))ok[i][j][t].set(u);
    }
    LL total=0;int tested=0;
    for(int t:dom[0])for(int u:dom[1]){
        if(!(ok[0][1][t].w[u/64]>>(u%64)&1))continue;
        Bits first;for(int k=0;k<6;++k)first.w[k]=ok[0][3][t].w[k]&ok[1][3][u].w[k];
        for(int k=0;k<6;++k)for(auto m=ok[0][2][t].w[k]&ok[1][2][u].w[k];m;m&=m-1){
            int v=64*k+__builtin_ctzll(m);
            for(int j=0;j<6;++j){
                auto cand=first.w[j]&ok[2][3][v].w[j];
                total+=__builtin_popcountll(cand);
                // Count every configuration exactly; order-test a deterministic
                // spread, rather than calling an untested graph excluded.
                if(cand&&tested<16&&(tested==0||((t*421+u*71+v*13+j)%37==0))){
                    ptype[0]=t;ptype[1]=u;ptype[2]=v;ptype[3]=64*j+__builtin_ctzll(cand);
                    sample();++tested;
                }
            }
        }
    }
    return total;
}
int main(){
    for(auto&v:label)fill(v,v+4,-1);
    for(int z=0;z<5;++z)label[a[z]][b[z]]=label[b[z]][a[z]]=z;
    int k=0;for(int i=0;i<5;++i)for(int j=i+1;j<5;++j)didx[i][j]=didx[j][i]=k++;
    for(int i=0;i<4;++i){array<int,4>x{};types(i,0,0,x);}
    for(E=89;E<=90;++E){
        lim=E-85;int n=0,yes=0,labelled=0,positive=0;LL total=0;
        exam=blue6=badmin=badstar=noorder=unknown=0;
        for(dm=0;dm<1024;++dm)if(pc(dm)==lim){
            vector<int>orbit;
            for(int f=0;f<4;++f){
                int zmap[5];int P[]={int(!!(f&1)),int(!(f&1)),2+int(!!(f&2)),2+int(!(f&2))};
                for(int z=0;z<5;++z)zmap[z]=label[P[a[z]]][P[b[z]]];
                int im=0;for(int i=0;i<5;++i)for(int j=i+1;j<5;++j)
                    if(dm&bit(didx[i][j]))im|=bit(didx[zmap[i]][zmap[j]]);
                orbit.push_back(im);
            }
            sort(orbit.begin(),orbit.end());orbit.erase(unique(orbit.begin(),orbit.end()),orbit.end());
            if(dm!=orbit[0])continue;
            LL c=run();++n;yes+=c>0;labelled+=orbit.size();positive+=(c>0)*orbit.size();total+=c*orbit.size();
        }
        printf("E=%d blue-double edges=%d; double-graph orbits %d, red-K5-feasible %d; labelled patterns %d, feasible %d; exact feasible configurations %lld (fixed anchors, quotient only within singleton classes)\n",
               E,lim,n,yes,labelled,positive,total);
        printf("sampled=%lld blueK6=%lld lower-s anchor=%lld invalid degree-six star=%lld no order=%lld order UNKNOWN=%lld verified=%lld\n",
               exam,blue6,badmin,badstar,noorder,unknown,verified);fflush(stdout);
    }
}
'''
with TemporaryDirectory(prefix="five_single_pairs_") as tmp:
    p=Path(tmp)
    (p/"rect.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "c++","-O3","-std=c++17","rect.cpp","-o","rect"],cwd=p,check=True)
    subprocess.run([str(p/"rect")],cwd=p,check=True,timeout=265)
```
