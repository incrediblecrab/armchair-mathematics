```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# Finish the b=35 case at q=8. The only required repair is six odd
# terms with coordinate sum (4,4,4,4,4,4). Its divided residue is 63.
# For small supports enumerate nested cap masks by cardinality, and
# reuse squarefree subset-sum tables across supports with a common prefix.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#if defined(__BMI2__)
#include <immintrin.h>
#endif
using namespace std;
using U=unsigned;
using T=unsigned long long;
using Clock=chrono::steady_clock;
const U F=(1u<<25)-1;
int wt(U x){return __builtin_popcount(x);}
int ix(U x){return __builtin_ctz(x);}
int g[25];
U deposit(U x,U m){
#if defined(__BMI2__)
    return _pdep_u32(x,m);
#else
    U a=0;
    for(;x;x>>=1,m&=m-1)if(x&1)a|=m&-m;
    return a;
#endif
}
int add(int a,int b){return a^b^((a>>6)&(b>>6));}
int neg(int a){return a^(a>>6);}
vector<unsigned short> ns;
struct Rep{U e;int w;};
vector<Rep> reps[26];
struct Tab{T a[25][64];};
Tab pref[26];
Clock::time_point deadline;
struct Stop{};
void check(){if(Clock::now()>deadline)throw Stop{};}
void setup(){
    int A[5]={0,6,5,3,7};
    for(int i=0;i<25;i++)g[i]=A[i/5]+8*A[i%5];
    // Store the NEGATIVE of each subset sum, for direct target lookup.
    ns.resize(1u<<25);
    for(U m=1;m<=F;m++)ns[m]=add(ns[m&(m-1)],neg(g[ix(m)]<<6));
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
        int n=wt(hole);
        if(n<9 || n>13 || seen[hole])continue;
        int w=0;
        for(auto &z:perms){
            U v=z[0][hole&31]|z[1][hole>>5&31]|z[2][hole>>10&31]|
                z[3][hole>>15&31]|z[4][hole>>20&31];
            if(!seen[v]){seen[v]=1;++w;}
        }
        reps[25-n].push_back({F^hole,w});
    }
}
T xo(T a,int k){
    const T low[]={0x5555555555555555ULL,0x3333333333333333ULL,
        0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,
        0x0000ffff0000ffffULL,0x00000000ffffffffULL};
    for(U t=k;t;t&=t-1){int i=ix(t),d=1<<i;
        a=((a&low[i])<<d)|((a>>d)&low[i]);}
    return a;
}
void append(int depth,int cell){
    int v=g[cell],top=depth+4;
    auto &dst=pref[depth+1];auto &src=pref[depth];
    memcpy(dst.a,src.a,(top+1)*sizeof(src.a[0]));
    for(int j=1;j<=top;j++)for(int p=0;p<64;p++){
        T b=src.a[j-1][p];
        if(b)dst.a[j][p^v]|=xo(b,p&v);
    }
}
bool has(const Tab& t,int n,int z){
    if(n<0 || n>24)return false;
    return t.a[n][z>>6]>>(z&63)&1;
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
long long tested,cachehits;
U badK,badJ;
U find_doubles(const Tab& t,U K,U J){
    // Return the subset actually used twice. This certifies all other
    // third-copy masks containing that subset for the same K.
    for(U z=J;z;z=(z-1)&J){
        U free=K^z;int n=24-2*wt(z),v=ns[z]>>6;
        for(U y=free;;y=(y-1)&free){
            if(has(t,n-wt(y),ns[y]^v))return z;
            if(!y)break;
        }
    }
    return 0;
}
bool covers(U E,int s,const Tab& t){
    int d=35-s;
    U N=1u<<s;
    vector<T> single(N>>6),dbl(N>>6);
    U m=0;
    for(U block=0;block<N/64;block++){
        T x=0,y=0;
        for(int j=0;j<64;j++,m=(m-E)&E){
            int z=ns[m],n=wt(m);
            x|=T(has(t,24-n,z))<<j;
            y|=T(has(t,24-2*n,z>>6))<<j;
        }
        single[block]=x;dbl[block]=y;
    }
    close_up(single,s);close_up(dbl,s);
    for(U block=0;block<N/64;block++)for(T live=~single[block];live;live&=live-1){
        U k=64*block+__builtin_ctzll(live);int n=wt(k),j=d-n;
        if(j<0 || j>n)continue;
        U K=deposit(k,E);
        U limit=1u<<n,comb=(1u<<j)-1;
        vector<U> certs;
        while(comb<limit){
            U z=deposit(comb,k);
            if(!(dbl[z>>6]>>(z&63)&1)){
                U J=deposit(z,E);
                bool hit=false;
                for(U a:certs)if(!(a&~J)){hit=true;break;}
                if(hit)++cachehits;
                else{
                    ++tested;
                    U a=find_doubles(t,K,J);
                    if(!a){badK=K;badJ=J;return false;}
                    certs.push_back(a);
                }
            }
            if(!comb)break;
            U b=comb&-comb,r=comb+b;comb=r|(((comb^r)>>2)/b);
        }
    }
    return true;
}
long long choose(int n,int k){
    long long t=1;for(int i=1;i<=k;i++)t=t*(n-i+1)/i;return t;
}
int main(){
    deadline=Clock::now()+chrono::seconds(267);
    setup();pref[0].a[0][0]=1;pref[0].a[3][0]=T(1)<<63;
    for(int s=12;s<=16;s++){
        int start=s==16?22395:0;
        long long old=0,good=0,open=0;U prev=0;tested=cachehits=0;
        for(int idx=0;idx<(int)reps[s].size();idx++){
            auto rec=reps[s][idx];if(idx<start){old+=rec.w;continue;}
            if(Clock::now()>deadline){
                printf("PARTIAL b=35 s=%d next=%d old=%lld closed=%lld unresolved=%lld mixed_checks=%lld\n",
                       s,idx,old,good,open,tested);return 0;
            }
            U diff=rec.e^prev;
            U suffix=diff?((1u<<(32-__builtin_clz(diff)))-1):0;
            int dep=wt(rec.e&~suffix);
            for(U m=rec.e&suffix;m;){
                int i=31-__builtin_clz(m);m^=1u<<i;append(dep++,i);
            }
            if(dep!=s)abort();prev=rec.e;
            if(covers(rec.e,s,pref[s]))good+=rec.w;
            else{
                if(!open)printf("REPAIR MISS ONLY s=%d U=%u K=%u J=%u\n",s,rec.e,badK,badJ);
                open+=rec.w;
            }
        }
        if(old+good+open!=choose(25,s) || (start && old!=1299116))abort();
        printf("DONE b=35 s=%d from=%d old=%lld closed=%lld unresolved=%lld mixed_checks=%lld reused=%lld\n",
               s,start,old,good,open,tested,cachehits);fflush(stdout);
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
