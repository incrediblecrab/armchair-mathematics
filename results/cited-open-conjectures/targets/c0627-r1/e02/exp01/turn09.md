```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# For s occupied cells, B=floor(M/2) has total at least ceil((90-s)/2).
# Write B=2H+X.  Test every H and every possible X of the minimum
# required size, with |H union X|<=s. A 24-term mod-4 selection in B
# doubles to a 48-term selection in the actual matrix.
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
using Profile=array<unsigned char,7>;
using Clock=chrono::steady_clock;
const U FULL=(1u<<25)-1;
int wt(U x){return __builtin_popcount(x);}
int ix(U x){return __builtin_ctz(x);}
int g[25]; U coords[6];
struct Rep{U H;int w;};
vector<Rep> reps[18];
vector<Profile> front[18];
Clock::time_point deadline;
struct Stop{};
void check(){if(Clock::now()>=deadline)throw Stop{};}
T shiftxor(T x,int k){
    const T low[]={0x5555555555555555ULL,0x3333333333333333ULL,
        0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,
        0x0000ffff0000ffffULL,0x00000000ffffffffULL};
    for(U t=k;t;t&=t-1){int i=ix(t),d=1<<i;
        x=((x&low[i])<<d)|((x>>d)&low[i]);}
    return x;
}
bool le(const Profile&a,const Profile&b){
    for(int k=0;k<7;k++)if(a[k]>b[k])return false;
    return true;
}
void setup(){
    int A[5]={0,6,5,3,7};
    for(int i=0;i<25;i++){
        g[i]=A[i/5]+8*A[i%5];
        for(int k=0;k<6;k++)if(g[i]>>k&1)coords[k]|=1u<<i;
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
    for(U m=0;m<=FULL;m++){
        if(seen[m])continue;
        int n=wt(m);
        if(n>17)continue;
        int w=0;
        for(auto &z:perms){
            U v=z[0][m&31]|z[1][m>>5&31]|z[2][m>>10&31]|
                z[3][m>>15&31]|z[4][m>>20&31];
            if(!seen[v]){seen[v]=1;++w;}
        }
        reps[n].push_back({m,w});
        U basis[25],word[7]={};int piv[7]={},dim=0;
        for(U e=m;e;e&=e-1){
            int i=ix(e),v=g[i]|64;U y=1u<<i;
            while(v){
                int j=31-__builtin_clz(v);
                if(!piv[j]){piv[j]=v;word[j]=y;break;}
                v^=piv[j];y^=word[j];
            }
            if(!v)basis[dim++]=y;
        }
        T targets[7]={};U y=0;
        for(int t=1;t<(1<<dim);t++){
            y^=basis[ix(t)];
            int j=wt(y),c=0;
            if(j<4 || j>16 || (j&1))abort();
            for(int k=0;k<6;k++)c|=((wt(y&coords[k])>>1)&1)<<k;
            targets[(j-4)/2]|=T(1)<<c;
        }
        Profile cnt;
        for(int j=0;j<7;j++)cnt[j]=__builtin_popcountll(targets[j]);
        bool dominated=false;
        for(auto &z:front[n])if(le(z,cnt)){dominated=true;break;}
        if(!dominated){
            auto &f=front[n];
            f.erase(remove_if(f.begin(),f.end(),[&](const Profile&z){return le(cnt,z);}),f.end());
            f.push_back(cnt);
        }
    }
}
bool filter(U H,int x){
    T a[17]={1};int n=0;
    for(U e=H;e;e&=e-1){
        int v=g[ix(e)];++n;
        for(int j=n;j>=1;j--)a[j]|=shiftxor(a[j-1],v);
    }
    if(a[12]&1)return true;
    Profile p;
    for(int j=0;j<7;j++)p[j]=64-__builtin_popcountll(a[10-j]);
    // If x>17 it suffices to use any 17 middle bits.
    for(const auto &f:front[min(x,17)])if(le(f,p))return false;
    return true;
}

struct Local{
    U H,badX=0;
    int h,x,s,N;
    vector<int> cols;
    vector<unsigned char> par,carry,ok;
    array<vector<U>,128> ys;
    array<array<vector<U>,64>,17> zs;
    Local(U H,int x,int s):H(H),h(wt(H)),x(x),s(s),N(1<<h),par(N),carry(N),ok(N){
        for(U m=H;m;m&=m-1)cols.push_back(ix(m));
        for(int m=0;m<N;m++){
            if(m){
                int p=m&(m-1),v=g[cols[ix(m)]];
                par[m]=par[p]^v;carry[m]=carry[p]^(par[p]&v);
            }
            int j=wt(m);
            ys[par[m]+64*(j&1)].push_back(m);
            zs[j][par[m]].push_back(m);
        }
    }
    // A witness is Y+T+2Z; Y,Z are inside H, T outside.
    // On H only Y intersect Z needs the middle bit (membership in K).
    bool uses(U K,int n,int p,int c){
        for(U y:ys[p+64*(n&1)]){
            int j=(24-n-wt(y))/2;
            if(j<0 || j>h)continue;
            for(U z:zs[j][carry[y]^c^p])if(!(y&z&~K))return true;
        }
        return false;
    }
    U expand(U k)const{
        U v=0;for(;k;k&=k-1)v|=1u<<cols[ix(k)];return v;
    }
    // Search outside all forced exclusions exactly. Whenever a witness using
    // outside subset T is found, any bad solution must omit a cell of T.
    bool outside(U K,U pool,int need){
        if(wt(pool)<need)return false;
        U pick=0,p=pool;
        for(int i=0;i<need;i++){pick|=p&-p;p&=p-1;}
        U ban=0;
        for(int sz=2;sz<=need&&!ban;sz++){
            for(U t=pick;t;t=(t-1)&pick){
                if(wt(t)!=sz)continue;
                int v=0,c=0;
                for(U e=t;e;e&=e-1){int a=g[ix(e)];c^=v&a;v^=a;}
                if(uses(K,sz,v,c)){ban=t;break;}
            }
        }
        if(!ban){badX=expand(K)|pick;return true;}
        if(wt(pool)==need)return false;
        for(U b=ban;b;b&=b-1)if(outside(K,pool^(b&-b),need))return true;
        return false;
    }
    bool all_good(){
        for(U y:ys[0]){
            int j=(24-wt(y))/2;
            if(j<0 || j>h)continue;
            for(U z:zs[j][carry[y]])if(!(y&z))return true;
            for(U z:zs[j][carry[y]])ok[y&z]=1;
        }
        for(int b=1;b<N;b*=2)
            for(int m=0;m<N;m+=2*b)
                for(int i=0;i<b;i++)ok[m+b+i]|=ok[m+i];
        for(int k=0;k<N;k++){
            if(ok[k])continue;
            int need=x-wt(k);
            if(need<0 || need>s-h)continue;
            if(!need){badX=expand(k);return false;}
            U pool=FULL^H;
            for(U e=pool;e;e&=e-1){
                int i=ix(e);
                if(uses(k,1,g[i],0))pool^=1u<<i;
            }
            if(outside(k,pool,need))return false;
        }
        return true;
    }
};
int main(int argc,char**argv){
    deadline=Clock::now()+chrono::seconds(265);
    setup();
    // Independently check the heavy-only shortcut; all larger H contain a 16-set.
    for(auto a:reps[16])if(!filter(a.H,0))abort();
    int starts=atoi(argv[1]),starth=atoi(argv[2]),starti=atoi(argv[3]);
    for(int s=starts;s<=25;s+=2){
        int threshold=(91-s)/2;
        long long rem=0;
        for(int h=max((threshold-s+1)/2,s==starts?starth:0);h<=15;h++){
            int x=max(0,threshold-2*h),i0=s==starts && h==starth?starti:0;
            long long old=0,newly=0,left=0,leftorb=0;
            for(int i=i0;i<(int)reps[h].size();i++){
                auto a=reps[h][i];
                try{check();}catch(Stop){
                    printf("PARTIAL s=%d h=%d next_i=%d from=%d old=%lld local=%lld openH=%lld\n",
                           s,h,i,i0,old,newly,left);return 0;
                }
                if(filter(a.H,x)){old+=a.w;continue;}
                Local v(a.H,x,s);
                if(v.all_good())newly+=a.w;
                else{
                    if(wt(v.badX)!=x || wt(a.H|v.badX)>s)abort();
                    if(leftorb<3)printf("COARSE ONLY s=%d h=%d H=%u X=%u\n",s,h,a.H,v.badX);
                    left+=a.w;++leftorb;
                }
            }
            rem+=left;
            printf("DONE s=%d h=%d from=%d orbits=%zu old=%lld local=%lld openH=%lld open_orbits=%lld\n",
                   s,h,i0,reps[h].size(),old,newly,left,leftorb);fflush(stdout);
        }
        printf("LAYER s<=%d coarse_total>=%d unresolved_labeled_heavy_sets=%lld\n",
               s,threshold,rem);fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    path = Path(td)
    (path/"caps.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-march=native",
                    "-std=c++17", str(path/"caps.cc"), "-o", str(path/"caps")], check=True)
    subprocess.run([str(path/"caps"), "17", "10", "0"], check=True, timeout=282)
```
