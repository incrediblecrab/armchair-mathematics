```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# Index by the support U of floor(M/2), not by the support of an individual
# bit. At total b write floor(M/2)=1_U+1_K+1_J, J subset K subset U.
# For fixed U the squarefree subset sums of U are shared by ALL cap models.
# Two subset-closure tables discard most K,J before the exact mixed test.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=unsigned;
using T=unsigned long long;
using Clock=chrono::steady_clock;
const U F=(1u<<25)-1;
int wt(U m){return __builtin_popcount(m);}
int ix(U m){return __builtin_ctz(m);}
int g[25],coord[6];
int add(int a,int b){return a^b^(((a>>6)&(b>>6))&63);}
int neg(int a){return a^(a>>6);}
vector<unsigned short> gs;
struct Rep{U m;int w;};
vector<Rep> reps[26];
Clock::time_point deadline;
struct Stop{};
void check(){if(Clock::now()>deadline)throw Stop{};}
void setup(){
    int A[5]={0,6,5,3,7};
    for(int i=0;i<25;i++){
        g[i]=(A[i/5]+8*A[i%5])<<6;
        for(int j=0;j<6;j++)if(g[i]>>(6+j)&1)coord[j]|=1u<<i;
    }
    gs.resize(1u<<25);
    for(U m=1;m<=F;m++)gs[m]=add(gs[m&(m-1)],g[ix(m)]);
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
    for(U hole=0;hole<=F;hole++){
        if(seen[hole] || wt(hole)>13)continue;
        int w=0;
        for(auto &z:perms){
            U v=z[0][hole&31]|z[1][hole>>5&31]|z[2][hole>>10&31]|
                z[3][hole>>15&31]|z[4][hole>>20&31];
            if(!seen[v]){seen[v]=1;++w;}
        }
        reps[25-wt(hole)].push_back({F^hole,w});
    }
}
vector<int> repairs(){
    // Only need coordinate-uniform six-term repairs. Verify each claimed
    // target on every 20-subset, up to coordinate permutations and swap.
    vector<U> words[4];
    for(U m=63;m<(1u<<25);){
        int n=wt(m&coord[0]);bool ok=!(n&1);
        for(int i=1;i<6;i++)if(wt(m&coord[i])!=n)ok=false;
        if(ok)words[n/2].push_back(m);
        U b=m&-m,r=m+b;m=r|(((m^r)>>2)/b);
    }
    vector<int> out;
    for(int k=0;k<4;k++){
        bool all=true;
        for(auto a:reps[20]){
            bool ok=false;
            for(U w:words[k])if(!(w&~a.m)){ok=true;break;}
            if(!ok){all=false;break;}
        }
        if(all)out.push_back(((k&1)?4032:0)|((k&2)?63:0));
    }
    return out;
}
struct Tab{T a[25][64]{};};
T xo(T a,int k){
    const T low[]={0x5555555555555555ULL,0x3333333333333333ULL,
        0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,
        0x0000ffff0000ffffULL,0x00000000ffffffffULL};
    for(U t=k;t;t&=t-1){int i=ix(t),d=1<<i;
        a=((a&low[i])<<d)|((a>>d)&low[i]);}
    return a;
}
void append(Tab& t,int i){
    int v=g[i]>>6;
    for(int n=24;n;n--)for(int p=0;p<64;p++)
        t.a[n][p^v]|=xo(t.a[n-1][p],p&v);
}
bool target(const Tab& t,int n,int z){
    if(n<0 || n>24)return false;
    z=neg(z);return (t.a[n][z>>6]>>(z&63))&1;
}
void close_up(vector<T>& bits,int s){
    const T lo[]={0x5555555555555555ULL,0x3333333333333333ULL,
        0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,
        0x0000ffff0000ffffULL,0x00000000ffffffffULL};
    for(auto &v:bits)for(int j=0;j<6;j++)v|=(v&lo[j])<<(1<<j);
    for(int i=6;i<s;i++){
        int b=1<<(i-6);
        for(int j=0;j<(int)bits.size();j+=2*b)
            for(int k=0;k<b;k++)bits[j+b+k]|=bits[j+k];
    }
}
U scatter(U k,U m){
    U a=0;
    for(;k;k>>=1,m&=m-1)if(k&1)a|=m&-m;
    return a;
}
U badK,badJ;
long long mixed,loops;
bool mixed_hit(const Tab& t,U K,U J){
    // Use two extra copies on Z, one on Y, none elsewhere.
    // These are ALL selections in the extra caps, not just digit-aligned ones.
    ++mixed;
    for(U z=J;;z=(z-1)&J){
        U free=K^z;int n=24-2*wt(z),v=gs[z]>>6;
        for(U y=free;;y=(y-1)&free){
            if(target(t,n-wt(y),gs[y]^v))return true;
            if(!y)break;
        }
        if(!z)break;
    }
    return false;
}
bool covers(U E,int s,int b,const vector<int>& rs){
    Tab t;t.a[0][0]=1;
    for(int z:rs)t.a[3][z>>6]|=T(1)<<(z&63);
    for(U m=E;m;m&=m-1)append(t,ix(m));
    if(t.a[24][0]&1)return true;
    int d=b-s;
    U N=1u<<s;
    vector<T> single(N>>6),dbl(N>>6);
    // Translate the target rows only once per support.
    static unsigned char a[26][4096],c[26][64];
    for(int j=0;j<=s;j++){
        for(int z=0;z<4096;z++)a[j][z]=target(t,24-j,z);
        for(int p=0;p<64;p++)c[j][p]=target(t,24-2*j,p);
    }
    U m=0;
    for(U block=0;block<N/64;block++){
        T x=0,y=0;
        for(int j=0;j<64;j++,m=(m-E)&E){
            int z=gs[m],n=wt(m);
            x|=T(a[n][z])<<j;y|=T(c[n][z>>6])<<j;
        }
        single[block]=x;dbl[block]=y;
    }
    close_up(single,s);close_up(dbl,s);
    for(U block=0;block<N/64;block++){
        if(!(block&16383))check();
        T live=~single[block];
        for(;live;live&=live-1){
            U k=64*block+__builtin_ctzll(live);int n=wt(k),j=d-n;
            if(j<0 || j>n)continue;
            U K=scatter(k,E);
            for(U z=k;;z=(z-1)&k){
                if((++loops&16777215)==0)check();
                if(wt(z)==j && !(dbl[z>>6]>>(z&63)&1)){
                    U J=scatter(z,E);
                    if(!mixed_hit(t,K,J)){badK=K;badJ=J;return false;}
                }
                if(!z)break;
            }
        }
    }
    return true;
}
int main(){
    deadline=Clock::now()+chrono::seconds(263);
    setup();auto fix=repairs();
    printf("Universal six-term repairs for 20 odd cells (divided C4 encoding):");
    for(int z:fix)printf(" %d",z);printf("\n");fflush(stdout);
    for(int b:{36,35}){
        vector<int> rs=b==35?fix:vector<int>{};
        // b=36, s<=19 was exhausted earlier. At b=35 test those
        // smaller supports too if time permits.
        for(int s=25;s>=(b==36?20:12);s--){
            long long good=0,left=0;int idx=0;loops=mixed=0;
            for(auto rec:reps[s]){
                try{
                    check();
                    if(covers(rec.m,s,b,rs))good+=rec.w;
                    else{
                        if(!left)printf("DIVIDED FILTER MISS ONLY b=%d U=%u K=%u J=%u\n",b,rec.m,badK,badJ);
                        left+=rec.w;
                    }
                }catch(Stop{}){
                    return 2;
                }
                ++idx;
            }
            printf("DONE b=%d support_of_B=%d orbits=%d closed=%lld unresolved_supports=%lld mixed_checks=%lld\n",
                   b,s,idx,good,left,mixed);fflush(stdout);
        }
    }
}
'''
src = src.replace('}catch(Stop{}){\n                    return 2;', '''}catch(Stop){
                    printf("PARTIAL b=%d s=%d next=%d closed=%lld unresolved_supports=%lld mixed_checks=%lld\\n",
                           b,s,idx,good,left,mixed);return 0;''')
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "caps.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    "-march=native", str(p/"caps.cc"), "-o", str(p/"caps")], check=True)
    subprocess.run([str(p/"caps")], check=True, timeout=282)
```
