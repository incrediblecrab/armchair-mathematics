```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# Keep all 4096 residues, not just cardinalities of individual fibers.
# Seed a reachability table with repairs guaranteed for every odd-bit placement.
# Adding a heavy cell permits 0,1,2 copies in the divided problem; adding a
# middle-bit cell permits 0,1. The two sets may overlap. Search the possible
# secondary sets by integer (0/1) branching, pruning every one-cell completion.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstring>
#include <vector>
using namespace std;
using U=unsigned;
using T=unsigned long long;
using Clock=chrono::steady_clock;
const U F=(1u<<25)-1;
int wt(U m){return __builtin_popcount(m);}
int ix(U m){return __builtin_ctz(m);}
int g[25],negone[25],coords[6];
struct Rep{U m;int w;};
vector<Rep> reps[26];
struct Tab{T a[25][64];};
Tab prefixes[26],branch[26];
Clock::time_point deadline;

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
        int v=g[i]=A[i/5]+8*A[i%5];negone[i]=(v<<6)|v;
        for(int k=0;k<6;k++)if(v>>k&1)coords[k]|=1u<<i;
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
                int v=wt(w&coords[k]);if(v&1)abort();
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
    for(int j=0;j<=top;j++){
        for(int p=0;p<64;p++){
            T t=src.a[j][p];
            if(j && t!=~T(0)){
                int prev=p^v;
                t|=xo(src.a[j-1][prev],prev&v);
                if(cap==2 && j>=2 && t!=~T(0))t|=xo(src.a[j-2][p],v);
            }
            dst.a[j][p]=t;
        }
    }
    if(top<24)memset(dst.a[top+1],0,(24-top)*sizeof(dst.a[0]));
}
long long nodes,localnodes;
U badset;
enum Result{CLOSED,REMAINS,BUDGET};
Result dfs(const Tab& t,U pool,U chosen,int need,int cap,int top,int depth){
    if(++localnodes>1200)return BUDGET;
    ++nodes;
    if(t.a[24][0]&1)return CLOSED;
    if(!need){badset=chosen;return REMAINS;}
    for(U m=pool;m;m&=m-1){
        int i=ix(m),v=g[i];
        if((t.a[23][v]>>v&1) || (cap==2 && (t.a[22][0]>>v&1)))
            pool^=1u<<i;
    }
    if(wt(pool)<need)return CLOSED;
    if(need==1){badset=chosen|(pool&-pool);return REMAINS;}
    // If inclusion of cell i cannot complete a 24-term selection even with
    // any one other cell, the recursive call still considers all longer ones.
    while(wt(pool)>=need){
        U b=pool&-pool;pool^=b;
        int hi=min(24,top+cap);
        extend(t,branch[depth],ix(b),cap,hi);
        Result r=dfs(branch[depth],pool,chosen|b,need-1,cap,hi,depth+1);
        if(r!=CLOSED)return r;
    }
    return CLOSED;
}
long long choose(int n,int k){
    long long t=1;for(int i=1;i<=k;i++)t=t*(n-i+1)/i;return t;
}
int main(){
    deadline=Clock::now()+chrono::seconds(265);setup();
    for(int o:{24,22,20,0}){
        // b>=36 can be truncated to total 36 in 2H+X without any odd
        // repair: keep H when h<=15 and delete excess middle bits. All
        // h>=16 already have a length-12 binary zero sum on H.
        int b=o?(90-o)/2:36;
        Tab base=odd(o);
        int starttop=0;for(int j=0;j<25;j++)for(T z:base.a[j])if(z)starttop=j;
        for(int h=max(0,(b-25+1)/2);h<=15;h++){
            int x=b-2*h;
            // Small-heavy / dense-middle profiles are easier in reverse.
            bool rev=(x>=17);
            int primary=rev?x:h,pcap=rev?1:2,secondary=rev?h:x,scap=3-pcap;
            prefixes[0]=base;U previous=0;
            long long good=0,budget=0,miss=0;int first=0,idx=0;nodes=0;
            for(auto rec:reps[primary]){
                if(Clock::now()>=deadline){
                    printf("PARTIAL o=%d b=%d h=%d x=%d primary=%c next=%d closed=%lld budget=%lld filtermiss=%lld nodes=%lld\n",
                           o,b,h,x,rev?'X':'H',idx,good,budget,miss,nodes);return 0;
                }
                U diff=rec.m^previous;
                U suffix=diff?((1u<<(32-__builtin_clz(diff)))-1):0;
                int depth=wt(rec.m&~suffix);
                for(U m=rec.m&suffix;m;){
                    int i=31-__builtin_clz(m);m^=1u<<i;
                    extend(prefixes[depth],prefixes[depth+1],i,pcap,
                           min(24,starttop+(depth+1)*pcap));++depth;
                }
                if(depth!=primary)abort();
                previous=rec.m;localnodes=0;
                auto result=dfs(prefixes[depth],F,0,secondary,scap,
                                min(24,starttop+primary*pcap),0);
                if(result==CLOSED)good+=rec.w;
                else if(result==BUDGET)budget+=rec.w;
                else{
                    miss+=rec.w;
                    if(!first++){
                        U H=rev?badset:rec.m,X=rev?rec.m:badset;
                        if(wt(H)!=h || wt(X)!=x)abort();
                        printf("UNIVERSAL-REPAIR MISS (not a counterexample) o=%d b=%d H=%u X=%u\n",o,b,H,X);
                    }
                }
                ++idx;
            }
            if(good+budget+miss!=choose(25,primary))abort();
            printf("DONE o=%d b=%d h=%d x=%d primary=%c closed=%lld budget=%lld filtermiss=%lld nodes=%lld\n",
                   o,b,h,x,rev?'X':'H',good,budget,miss,nodes);fflush(stdout);
        }
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "layers.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    "-march=native", str(p/"layers.cc"), "-o", str(p/"layers")], check=True)
    subprocess.run([str(p/"layers")], check=True, timeout=282)
```
