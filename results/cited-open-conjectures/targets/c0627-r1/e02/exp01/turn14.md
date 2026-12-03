```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# For a partial set of secondary cells, join two remaining cells by an edge
# only if even their combined capacities cannot complete a witness. Every
# counterexample must extend to a clique of the required size. A proper
# coloring bounds that size; recompute the graph after each inclusion.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
using U=unsigned;
using T=unsigned long long;
using Clock=chrono::steady_clock;
const U F=(1u<<25)-1;
int wt(U x){return __builtin_popcount(x);}
int ix(U x){return __builtin_ctz(x);}
int g[25],coord[6];
struct Rep{U m;int w;};
vector<Rep> reps[26];
struct Tab{T a[25][64];};
Tab pref[26],stacktab[26];
Clock::time_point deadline;
struct Stop{};
long long nodes,colors,cliques;
int sum4(int a,int b){
    int p=a>>6,r=b>>6;
    return ((p^r)<<6)|((a^b^(p&r))&63);
}
int neg(int a){return a^(a>>6);}
T xo(T a,int k){
    const T low[]={0x5555555555555555ULL,0x3333333333333333ULL,
        0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,
        0x0000ffff0000ffffULL,0x00000000ffffffffULL};
    for(U t=k;t;t&=t-1){int i=ix(t),d=1<<i;
        a=((a&low[i])<<d)|((a>>d)&low[i]);}
    return a;
}
void setup(){
    int A[5]={0,6,5,3,7};
    for(int i=0;i<25;i++){
        int v=g[i]=A[i/5]+8*A[i%5];
        for(int k=0;k<6;k++)if(v>>k&1)coord[k]|=1u<<i;
    }
    using Perm=array<array<U,32>,5>;
    vector<Perm> perms;
    array<int,3>a={1,2,3};
    do{array<int,3>b={1,2,3};
        do{array<int,5>r={0,a[0],a[1],a[2],4},c={0,b[0],b[1],b[2],4};
            for(int t=0;t<2;t++){
                Perm z{};
                for(int i=0;i<5;i++)for(int m=1;m<32;m++){
                    int j=ix(m);
                    z[i][m]=z[i][m&(m-1)]|(1u<<(t?5*c[j]+r[i]:5*r[i]+c[j]));
                }
                perms.push_back(z);
            }
        }while(next_permutation(b.begin(),b.end()));
    }while(next_permutation(a.begin(),a.end()));
    vector<unsigned char> seen(1u<<25);
    for(U m=0;m<=F;m++){
        if(seen[m])continue;
        int w=0;
        for(auto &z:perms){
            U v=z[0][m&31]|z[1][m>>5&31]|z[2][m>>10&31]|
                z[3][m>>15&31]|z[4][m>>20&31];
            if(!seen[v]){seen[v]=1;++w;}
        }
        reps[wt(m)].push_back({m,w});
    }
}
Tab odd(int o){
    Tab ans;memset(&ans,255,sizeof(ans));
    for(auto r:reps[o]){
        Tab now{};
        int piv[7]={};U repr[7]={},basis[25];int dim=0;
        for(U m=r.m;m;m&=m-1){
            int i=ix(m),v=g[i]|64;U w=1u<<i;
            while(v){
                int j=31-__builtin_clz(v);
                if(!piv[j]){piv[j]=v;repr[j]=w;break;}
                v^=piv[j];w^=repr[j];
            }
            if(!v)basis[dim++]=w;
        }
        U w=0;
        for(int t=0;t<(1<<dim);t++){
            if(t)w^=basis[ix(t)];
            int p=0,c=0;
            for(int k=0;k<6;k++){
                int v=wt(w&coord[k]);if(v&1)abort();
                p|=(v>>1&1)<<k;c|=(v>>2&1)<<k;
            }
            now.a[wt(w)/2][p]|=T(1)<<c;
        }
        for(int j=0;j<25;j++)for(int p=0;p<64;p++)ans.a[j][p]&=now.a[j][p];
    }
    Tab out=ans;
    array<int,3>a={0,1,2};
    do{array<int,3>b={0,1,2};
        do{for(int t=0;t<2;t++){
            int map[64]={};
            for(int v=0;v<64;v++)for(int i=0;i<3;i++){
                map[v]|=((v>>i)&1)<<(a[i]+3*t);
                map[v]|=((v>>(i+3))&1)<<(b[i]+3*(1-t));
            }
            for(int j=0;j<=o/2;j++)for(int p=0;p<64;p++){
                T keep=0;
                for(T y=out.a[j][p];y;y&=y-1){
                    int c=__builtin_ctzll(y);
                    if(ans.a[j][map[p]]>>map[c]&1)keep|=T(1)<<c;
                }
                out.a[j][p]=keep;
            }
        }}while(next_permutation(b.begin(),b.end()));
    }while(next_permutation(a.begin(),a.end()));
    return out;
}
void extend(const Tab& src,Tab& dst,int i,int cap,int top){
    int v=g[i];
    for(int j=0;j<=top;j++)for(int p=0;p<64;p++){
        T t=src.a[j][p];
        if(j && t!=~T(0)){
            int r=p^v; t|=xo(src.a[j-1][r],r&v);
            if(cap==2 && j>=2 && t!=~T(0))t|=xo(src.a[j-2][p],v);
        }
        dst.a[j][p]=t;
    }
    if(top<24)memset(dst.a[top+1],0,(24-top)*sizeof(dst.a[0]));
}
struct Test{int k,p;T bit;};
Test pairtest[25][25][4];
void prepare(){
    for(int i=0;i<25;i++)for(int j=0;j<25;j++)for(int u=1;u<=2;u++)for(int v=1;v<=2;v++){
        int z=neg(sum4(u==1?g[i]<<6:g[i],v==1?g[j]<<6:g[j]));
        pairtest[i][j][2*(u-1)+v-1]={24-u-v,z>>6,T(1)<<(z&63)};
    }
}
int color(U pool,const U adj[],int* order,int* bounds){
    int n=0,c=0;
    while(pool){
        ++c;U avail=pool;
        while(avail){
            int i=ix(avail);U b=1u<<i;
            order[n]=i;bounds[n++]=c;
            pool^=b;avail&=~(adj[i]|b);
        }
    }
    return n;
}
// Exact graph-only feasibility, with at most 25 vertices. A positive
// result is never itself used as a certificate.
bool canclique(U pool,const U adj[],int k){
    if(k<=1)return wt(pool)>=k;
    if(wt(pool)<k)return false;
    int o[25],b[25],n=color(pool,adj,o,b);
    for(int z=n-1;z>=0;--z){
        if(b[z]<k)return false;
        int i=o[z];pool^=1u<<i;
        if(canclique(pool&adj[i],adj,k-1))return true;
    }
    return false;
}
U bad;
bool remains(const Tab& t,U pool,U chosen,int need,int cap,int top,int depth){
    if(((++nodes)&4095)==0 && Clock::now()>deadline)throw Stop{};
    if(t.a[24][0]&1)return false;
    if(!need){bad=chosen;return true;}
    for(U m=pool;m;m&=m-1){
        int i=ix(m),v=g[i];
        if((t.a[23][v]>>v&1) || (cap==2 && (t.a[22][0]>>v&1)))pool^=1u<<i;
    }
    if(wt(pool)<need)return false;
    if(need==1){bad=chosen|(pool&-pool);return true;}
    U adj[25]={};
    for(U m=pool;m;m&=m-1){
        int i=ix(m);
        for(U n=m&(m-1);n;n&=n-1){
            int j=ix(n);
            bool hit=false;
            for(int k=0;k<(cap==1?1:4);k++){
                auto a=pairtest[i][j][k];
                if(t.a[a.k][a.p]&a.bit){hit=true;break;}
            }
            if(!hit){adj[i]|=1u<<j;adj[j]|=1u<<i;}
        }
    }
    int o[25],b[25],n=color(pool,adj,o,b);
    if(b[n-1]<need){++colors;return false;}
    if(!canclique(pool,adj,need)){++cliques;return false;}
    for(int z=n-1;z>=0;--z){
        if(b[z]<need)break;
        int i=o[z];U bit=1u<<i;pool^=bit;
        U next=pool&adj[i];
        if(wt(next)<need-1)continue;
        if(need==2){bad=chosen|bit|(next&-next);return true;}
        int hi=min(24,top+cap);
        extend(t,stacktab[depth],i,cap,hi);
        if(remains(stacktab[depth],next,chosen|bit,need-1,cap,hi,depth+1))return true;
    }
    return false;
}
int main(){
    deadline=Clock::now()+chrono::seconds(267);setup();prepare();
    for(int o:{22,20,0}){
        int b=o?(90-o)/2:36;Tab base=odd(o);
        int starttop=0;for(int j=0;j<25;j++)for(T z:base.a[j])if(z)starttop=j;
        for(int h=max(0,(b-25+1)/2);h<=15;h++){
            if(o==22 && h!=9 && h!=10)continue;
            if(o==20 && h<8)continue;
            int x=b-2*h;
            // Color bounds are particularly effective when many secondary
            // vertices must be chosen. Keep the primary on the heavy side
            // unless the complementary X is almost full.
            bool rev=x>=20;
            int primary=rev?x:h,pcap=rev?1:2,sec=rev?h:x,scap=3-pcap;
            U prev=0;pref[0]=base;int idx=0;nodes=colors=cliques=0;
            long long good=0,miss=0;
            for(auto rec:reps[primary]){
                try{
                    if(Clock::now()>=deadline)throw Stop{};
                    U diff=rec.m^prev;
                    U suffix=diff?((1u<<(32-__builtin_clz(diff)))-1):0;
                    int d=wt(rec.m&~suffix);
                    for(U m=rec.m&suffix;m;){
                        int i=31-__builtin_clz(m);m^=1u<<i;
                        extend(pref[d],pref[d+1],i,pcap,min(24,starttop+(d+1)*pcap));++d;
                    }
                    if(d!=primary)abort();prev=rec.m;
                    if(!remains(pref[d],F,0,sec,scap,min(24,starttop+d*pcap),0))good+=rec.w;
                    else{
                        if(!miss)printf("FIRST REPAIR MISS o=%d h=%d H=%u X=%u\n",o,h,rev?bad:rec.m,rev?rec.m:bad);
                        miss+=rec.w;
                    }
                }catch(Stop){
                    printf("PARTIAL o=%d b=%d h=%d x=%d next=%d closed=%lld filtermiss=%lld nodes=%lld\n",
                           o,b,h,x,idx,good,miss,nodes);return 0;
                }
                ++idx;
            }
            printf("DONE o=%d b=%d h=%d x=%d primary=%c orbits=%d closed=%lld filtermiss=%lld nodes=%lld color_prunes=%lld clique_prunes=%lld\n",
                   o,b,h,x,rev?'X':'H',idx,good,miss,nodes,colors,cliques);fflush(stdout);
        }
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "caps.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    "-march=native", str(p/"caps.cc"), "-o", str(p/"caps")], check=True)
    subprocess.run([str(p/"caps")], check=True, timeout=282)
```
