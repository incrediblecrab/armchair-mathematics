```python
import shutil, subprocess, tempfile
from pathlib import Path

# Keep the entire even-coordinate-sum fiber in C4^6, for every length
# (including odd lengths). Split B=2H+X as a sum of two sequences,
# not as a partition of the cells: H and X may overlap arbitrarily.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using namespace std;
using U=unsigned;
using T=unsigned long long;
using Profile=array<unsigned char,26>;
using Table=array<T,26>;
using Clock=chrono::steady_clock;
const U FULL=(1u<<25)-1;
int wt(U x){return __builtin_popcount(x);}
int ix(U x){return __builtin_ctz(x);}
int g[25];U coords[6];
struct Rep{U m;int w;};
vector<Rep> reps[26];
map<int,Profile> groups[26];
vector<Profile> mins[26];
Profile globalmin[26];
Clock::time_point deadline;

T shiftxor(T x,int k){
    const T low[]={0x5555555555555555ULL,0x3333333333333333ULL,
        0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,
        0x0000ffff0000ffffULL,0x00000000ffffffffULL};
    for(U t=k;t;t&=t-1){int i=ix(t),d=1<<i;
        x=((x&low[i])<<d)|((x>>d)&low[i]);}
    return x;
}
struct Kernel{
    U basis[25];int dim=0;
    Kernel(U m){
        U word[6]={};int piv[6]={};
        for(U e=m;e;e&=e-1){
            int i=ix(e),v=g[i];U y=1u<<i;
            while(v){
                int j=31-__builtin_clz(v);
                if(!piv[j]){piv[j]=v;word[j]=y;break;}
                v^=piv[j];y^=word[j];
            }
            if(!v)basis[dim++]=y;
        }
    }
};
int carry(U y){
    int c=0;
    for(int k=0;k<6;k++)c|=((wt(y&coords[k])>>1)&1)<<k;
    return c;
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
    }while(next_permutation(array<int,1>{}.begin(),array<int,1>{}.begin())); // replaced below
}
'''
src = src[:src.index('    }while(next_permutation(array<int,1>')]
src += r'''
    vector<unsigned char> seen(1u<<25);
    for(auto &p:globalmin)p.fill(64);
    for(U m=0;m<=FULL;m++){
        if(seen[m])continue;
        int n=wt(m),w=0;
        for(auto &z:perms){
            U v=z[0][m&31]|z[1][m>>5&31]|z[2][m>>10&31]|
                z[3][m>>15&31]|z[4][m>>20&31];
            if(!seen[v]){seen[v]=1;++w;}
        }
        reps[n].push_back({m,w});
        // Only odd x are needed at thresholds 35 and 33; even x at 34.
        Table counts{};counts[0]=1;U y=0;Kernel ker(m);
        for(int i=1;i<(1<<ker.dim);i++){
            y^=ker.basis[ix(i)];counts[wt(y)]|=T(1)<<carry(y);
        }
        // Grouping is only an acceleration: the componentwise minima give
        // rigorous lower bounds for every member regardless of group key.
        int rd[5]={},cd[5]={};
        for(U e=m;e;e&=e-1){int i=ix(e);++rd[i/5];++cd[i%5];}
        int k1=rd[0]+6*rd[4],k2=cd[0]+6*cd[4];
        int key=min(k1,k2)*36+max(k1,k2);
        auto it=groups[n].find(key);
        if(it==groups[n].end()){
            Profile top;top.fill(64);it=groups[n].emplace(key,top).first;
        }
        for(int j=0;j<=25;j++){
            unsigned char v=__builtin_popcountll(counts[j]);
            it->second[j]=min(it->second[j],v);
            globalmin[n][j]=min(globalmin[n][j],v);
        }
    }
    for(int n=0;n<=25;n++){
        auto le=[](const Profile&a,const Profile&b){
            for(int j=0;j<=25;j++)if(a[j]>b[j])return false;return true;
        };
        for(auto &z:groups[n]){
            auto &p=z.second;auto &f=mins[n];bool skip=false;
            for(auto &v:f)if(le(v,p)){skip=true;break;}
            if(skip)continue;
            f.erase(remove_if(f.begin(),f.end(),[&](const Profile&v){return le(p,v);}),f.end());
            f.push_back(p);
        }
    }
}
bool covered(const Table& sums,int x){
    // sums[j] belongs to 2H, j is the length used from X.
    if(sums[0]&1)return true;
    Profile miss{};
    for(int j=0;j<=min(x,24);j++){
        miss[j]=64-__builtin_popcountll(sums[j]);
        if(globalmin[x][j]>miss[j])return true;
    }
    for(auto &p:mins[x]){
        bool hit=false;
        for(int j=0;j<=min(x,24);j++)if(p[j]>miss[j]){hit=true;break;}
        if(!hit)return false;
    }
    return true;
}
void extend(U H,U y,Table& sums){
    // Inside 2H choose one copy of y, and two of Z disjoint from y.
    // Because y is in the binary kernel, all sums here are in 2 C4^6.
    T subset[26]={1};int n=0,c=carry(y),ny=wt(y);
    for(U e=H&~y;e;e&=e-1){
        int v=g[ix(e)];++n;
        for(int j=n;j;j--)subset[j]|=shiftxor(subset[j-1],v);
    }
    for(int k=0;k<=n;k++){
        int j=24-ny-2*k;
        if(j>=0 && j<=24 && sums[j]!=~T(0))sums[j]|=shiftxor(subset[k],c);
    }
}
int main(){
    deadline=Clock::now()+chrono::seconds(266);
    setup();
    long long w16=0;for(auto a:reps[16]){
        Table sums{};extend(a.m,0,sums);if(!(sums[0]&1))abort();w16+=a.w;
    }
    printf("16-heavy shortcut independently verified for %lld H\n",w16);fflush(stdout);
    // Large H are settled above. In the following ranges sum B>=t and
    // |H union X|<=s imply x>=max(0,t-2h). Truncate X to that size.
    for(int s=21;s<=25;s+=2){
        int t=(91-s)/2;long long rem=0;
        for(int h=max(0,(t-s+1)/2);h<=15;h++){
            int x=max(0,t-2*h),i=0;
            long long simple=0,full=0,open=0;int openorb=0;
            for(auto a:reps[h]){
                if(Clock::now()>=deadline){
                    printf("PARTIAL s=%d h=%d next_i=%d simple=%lld full=%lld open=%lld\n",
                           s,h,i,simple,full,open);return 0;
                }
                ++i;
                Table sums{};extend(a.m,0,sums);
                if(covered(sums,x)){simple+=a.w;continue;}
                Kernel ker(a.m);U y=0;bool success=false;
                for(int j=1;j<(1<<ker.dim);j++){
                    y^=ker.basis[ix(j)];extend(a.m,y,sums);
                    if((j<4 || (j&7)==7) && covered(sums,x)){success=true;break;}
                }
                if(success || covered(sums,x))full+=a.w;
                else{
                    if(openorb<2)printf("FILTER MISS s=%d h=%d H=%u x=%d\n",s,h,a.m,x);
                    open+=a.w;++openorb;
                }
            }
            rem+=open;
            printf("DONE s=%d h=%d x=%d simple=%lld full=%lld openH=%lld open_orbits=%d\n",
                   s,h,x,simple,full,open,openorb);fflush(stdout);
        }
        printf("LAYER s<=%d t=%d unresolved_labeled_H=%lld\n",s,t,rem);fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"fiber.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-march=native",
                    str(p/"fiber.cc"),"-o",str(p/"fiber")],check=True)
    subprocess.run([str(p/"fiber")],check=True,timeout=281)
```
