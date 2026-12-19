```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# At support 16 write M=4H+2X+O, with binary masks. Since |O|<=16,
# |X|>=37-2|H|. It suffices to test X at this minimum population:
# deleting middle bits leaves a smaller sequence. Unlike the preceding
# filter, allow an odd selection on ANY cell of H, including H\X.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <vector>
using namespace std;
using U=unsigned;
using T=unsigned long long;
using V=array<int,7>;
using Clock=chrono::steady_clock;
int wt(U x){return __builtin_popcount(x);}
int ix(U x){return __builtin_ctz(x);}
const U FULL=(1u<<25)-1;
int g[25]; U coord[6];
struct Rep{U m;int w;};
vector<Rep> reps[17];
vector<V> front[17];
Clock::time_point deadline;
struct Stop{};
void check(){if(Clock::now()>deadline)throw Stop{};}

T shiftxor(T x,int k){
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
        for(int k=0;k<6;k++)if(g[i]>>k&1)coord[k]|=1u<<i;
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
        if(n>16 || n<5 || (n<11 && !(n&1)))continue;
        int w=0;
        for(auto &z:perms){
            U v=z[0][m&31]|z[1][m>>5&31]|z[2][m>>10&31]|
                z[3][m>>15&31]|z[4][m>>20&31];
            if(!seen[v]){seen[v]=1;++w;}
        }
        reps[n].push_back({m,w});
        if(!(n&1))continue;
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
            for(int k=0;k<6;k++)c|=(wt(y&coord[k])&2)<<(k+1);
            c>>=2;
            if(j<4 || j>16 || (j&1) || c>63)abort();
            targets[(j-4)/2]|=T(1)<<c;
        }
        V cnt;for(int j=0;j<7;j++)cnt[j]=__builtin_popcountll(targets[j]);
        auto le=[](const V&a,const V&b){
            for(int j=0;j<7;j++)if(a[j]>b[j])return false;
            return true;
        };
        bool dominated=false;
        for(auto &z:front[n])if(le(z,cnt)){dominated=true;break;}
        if(!dominated){
            auto &f=front[n];
            f.erase(remove_if(f.begin(),f.end(),[&](const V&z){return le(cnt,z);}),f.end());
            f.push_back(cnt);
        }
    }
}

bool old_filter(U H,int x){
    T a[17]={1};int n=0;
    for(U e=H;e;e&=e-1){
        int v=g[ix(e)];++n;
        for(int j=n;j>=1;j--)a[j]|=shiftxor(a[j-1],v);
    }
    if(a[12]&1)return true;
    V sizes;
    for(int j=0;j<7;j++)sizes[j]=__builtin_popcountll(a[10-j]);
    for(auto &f:front[x]){
        bool hit=false;
        for(int j=0;j<7;j++)if(sizes[j]+f[j]>64){hit=true;break;}
        if(!hit)return false;
    }
    return true;
}

struct Local{
    U H,badX=0;
    int h,x,N;
    vector<int> cols;
    vector<unsigned char> par,carry,ok;
    vector<U> ys[128],zs[17][64];
    Local(U H,int x):H(H),h(wt(H)),x(x),N(1<<h),par(N),carry(N),ok(N){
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
    // With outside odd set T, write the mod-4 selection as Y0+T+2Z.
    // Y0,Z are subsets of H. Each cell in their intersection needs cap 3;
    // these cells, and only these, are required to lie in K=X intersect H.
    bool uses(U K,int n,int p,int c){
        for(U y:ys[p+64*(n&1)]){
            int j=(24-n-wt(y))/2;
            if(j<0 || j>h)continue;
            int target=carry[y]^c^p;
            for(U z:zs[j][target])if(!(y&z&~K))return true;
        }
        return false;
    }
    U expand(U k)const{
        U v=0;for(;k;k&=k-1)v|=1u<<cols[ix(k)];return v;
    }
    // All singleton outside witnesses were excluded from pool already.
    // At leaves, check every possible remaining outside odd subset.
    bool bad_outside(U K,U pool,U chosen,int need){
        if(!need){
            for(U t=chosen;t;t=(t-1)&chosen){
                if(!(t&(t-1)))continue;
                int p=0,c=0;
                for(U e=t;e;e&=e-1){
                    int v=g[ix(e)];c^=p&v;p^=v;
                }
                if(uses(K,wt(t),p,c))return false;
            }
            badX=expand(K)|chosen;return true;
        }
        while(wt(pool)>=need){
            U b=pool&-pool;pool^=b;
            if(bad_outside(K,pool,chosen|b,need-1))return true;
        }
        return false;
    }
    bool all_good(){
        for(U y:ys[0]){
            int j=(24-wt(y))/2;
            if(j>h)continue;
            for(U z:zs[j][carry[y]])ok[y&z]=1;
        }
        if(ok[0])return true;
        for(int b=1;b<N;b*=2)
            for(int m=0;m<N;m+=2*b)
                for(int i=0;i<b;i++)ok[m+b+i]|=ok[m+i];
        for(int k=0;k<N;k++){
            if(ok[k])continue;
            int need=x-wt(k);
            if(need<0 || need>16-h)continue;
            if(!need){badX=expand(k);return false;}
            U pool=FULL^H;
            for(U e=pool;e;e&=e-1){
                int i=ix(e);
                if(uses(k,1,g[i],0))pool^=1u<<i;
            }
            if(bad_outside(k,pool,0,need))return false;
        }
        return true;
    }
};

int main(){
    deadline=Clock::now()+chrono::seconds(263);
    setup();
    for(int h=11;h<=16;h++){
        int x=37-2*h,idx=0;
        long long old=0,newly=0,remain=0,openorbits=0;
        for(auto rec:reps[h]){
            try{check();}catch(Stop){
                printf("PARTIAL h=%d next=%d old=%lld newly=%lld unresolved_H=%lld unresolved_orbits=%lld\n",
                       h,idx,old,newly,remain,openorbits);return 0;
            }
            if(old_filter(rec.m,x))old+=rec.w;
            else{
                Local sol(rec.m,x);
                if(sol.all_good())newly+=rec.w;
                else{
                    if(openorbits<3){
                        U X=sol.badX;
                        if(wt(X)!=x || wt(rec.m|X)>16)abort();
                        printf("NO ALL-EVEN SELECTION h=%d H=%u X=%u coarse_total=%d union=%d\n",
                               h,rec.m,X,2*h+x,wt(rec.m|X));
                    }
                    ++openorbits;remain+=rec.w;
                }
            }
            ++idx;
        }
        printf("COMPLETE h=%d all_orbits=%d old=%lld newly=%lld unresolved_H=%lld unresolved_orbits=%lld\n",
               h,idx,old,newly,remain,openorbits);fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "test.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    "-march=native", str(p/"test.cc"), "-o", str(p/"test")], check=True)
    subprocess.run([str(p/"test")], check=True, timeout=282)
```
