```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# Test the remaining q=8 supports together. If B=floor(M/2), then
# |B|>=33. For fixed H={B>=2}, write B=2H+X and truncate X to
# x=max(0,33-2|H|). Test actual C4^6 sums, including all parity fibers.
# A coarse miss is NOT a fine counterexample.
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
const U FULL=(1u<<25)-1;
int wt(U m){return __builtin_popcount(m);}
int ix(U m){return __builtin_ctz(m);}
int g[25];
unsigned short plusone[25][4096];
vector<unsigned short> groupSum;
struct Rep{U m;int w;};
vector<Rep> reps[26];
Clock::time_point deadline;
struct Stop{};
long long searchnodes=0,queries=0;
T xo(T x,int k){
    const T low[]={0x5555555555555555ULL,0x3333333333333333ULL,
        0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,
        0x0000ffff0000ffffULL,0x00000000ffffffffULL};
    for(U t=k;t;t&=t-1){int i=ix(t),d=1<<i;
        x=((x&low[i])<<d)|((x>>d)&low[i]);}
    return x;
}
void setup(){
    int A[5]={0,6,5,3,7};
    for(int i=0;i<25;i++){
        g[i]=A[i/5]+8*A[i%5];
        for(int z=0;z<4096;z++){
            int p=z>>6,c=z&63;
            plusone[i][z]=((p^g[i])<<6)|(c^(p&g[i]));
        }
    }
    groupSum.resize(1u<<25);
    for(U m=1;m<=FULL;m++)groupSum[m]=plusone[ix(m)][groupSum[m&(m-1)]];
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
    for(U m=0;m<=FULL;m++){
        if(seen[m])continue;
        int n=wt(m);
        if(n<4 || n>16)continue;
        int w=0;
        for(auto &z:perms){
            U v=z[0][m&31]|z[1][m>>5&31]|z[2][m>>10&31]|
                z[3][m>>15&31]|z[4][m>>20&31];
            if(!seen[v]){seen[v]=1;++w;}
        }
        reps[n].push_back({m,w});
    }
}

// Fixed-size clique search in the downward-closed complex of bad X.
// `extensions` returns all forbidden new cells for one already-chosen
// subset Y: Y plus that cell completes a 24-term zero sum with 2H.
struct Test{
    U H,bad=0;
    int h,x,d,offset;
    T dp[11][64];  // omitted terms from 2H: at most 33-24=9 (or 10 here)
    U cache[26][4096];
    unsigned stamp[26][4096]={};
    unsigned serial=0;
    bool hits(int j,int z)const{
        int k=2*h+j-24;
        if(k<0 || k>d)return false;
        int p=z>>6,c=(z&63)^offset;
        return (dp[k][p]>>c)&1;
    }
    U extensions(U y){
        int j=wt(y)+1,z=groupSum[y];
        if(2*h+j<24 || j>x)return 0;
        if(stamp[j][z]==serial)return cache[j][z];
        ++queries;U m=0;
        for(int i=0;i<25;i++)if(hits(j,plusone[i][z]))m|=1u<<i;
        stamp[j][z]=serial;return cache[j][z]=m;
    }
    bool dfs(U chosen,U pool,int need){
        if((++searchnodes&65535)==0 && Clock::now()>deadline)throw Stop{};
        if(!need){bad=chosen;return true;}
        while(wt(pool)>=need){
            U b=pool&-pool;pool^=b;
            if(need==1){bad=chosen|b;return true;}
            U next=pool;
            // All subsets not using b were already checked by the parent.
            U y=0;
            do{
                next&=~extensions(y|b);
                if(wt(next)<need-1)break;
                y=(y-chosen)&chosen;
            }while(y);
            if(wt(next)>=need-1 && dfs(chosen|b,next,need-1))return true;
        }
        return false;
    }
    bool all_good(U m,int t){
        H=m;h=wt(m);x=max(0,t-2*h);d=2*h+x-24;offset=groupSum[m]>>6;
        if(d>10 || d<0 || x>25)abort();
        // Fast path: exactly 12 doubletons with zero binary coordinate sum.
        if(h>=12){
            T a[17]={1};int n=0;
            for(U e=m;e;e&=e-1){
                int v=g[ix(e)];++n;
                for(int j=min(12,n);j;j--)a[j]|=xo(a[j-1],v);
            }
            if(a[12]&1)return true;
        }
        memset(dp,0,sizeof(dp));dp[0][0]=1;
        int n=0;
        for(U e=m;e;e&=e-1){
            int v=g[ix(e)];
            for(int copy=0;copy<2;copy++){
                ++n;
                for(int k=min(d,n);k>0;k--)for(int p=0;p<64;p++){
                    T mask=dp[k-1][p];
                    if(mask)dp[k][p^v]|=xo(mask,p&v);
                }
            }
        }
        if(hits(0,0))return true;
        ++serial;
        return !dfs(0,FULL&~extensions(0),x);
    }
};
int main(){
    deadline=Clock::now()+chrono::seconds(266);
    setup();
    static Test v;
    for(int h=16;h>=4;h--){
        int x=max(0,33-2*h);
        long long good=0,left=0;int misses=0,i=0;
        for(auto a:reps[h]){
            try{
                if(Clock::now()>deadline)throw Stop{};
                if(v.all_good(a.m,33))good+=a.w;
                else{
                    if(wt(v.bad)!=x)abort();
                    if(misses<3)printf("COARSE ONLY h=%d H=%u X=%u\n",h,a.m,v.bad);
                    ++misses;left+=a.w;
                }
            }catch(Stop){
                printf("PARTIAL h=%d next_i=%d x=%d goodH=%lld unresolvedH=%lld open_orbits=%d nodes=%lld queries=%lld\n",
                       h,i,x,good,left,misses,searchnodes,queries);return 0;
            }
            ++i;
        }
        printf("DONE coarse_total>=33 h=%d x=%d orbits=%d goodH=%lld unresolvedH=%lld open_orbits=%d nodes=%lld queries=%lld\n",
               h,x,i,good,left,misses,searchnodes,queries);fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p/"solver.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    "-march=native", str(p/"solver.cc"), "-o", str(p/"solver")], check=True)
    subprocess.run([str(p/"solver")], check=True, timeout=282)
```
