```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# Test the fine matrices, not just their pair-rounded caps. Write
# M=4H+2X+O. At coarse totals 33,34,35 the actual O has size 24,22,20.
# Compute the exact intersection of subset-sum tables over every such O.
# A target in this intersection is a repair available for EVERY placement
# of the odd caps, though its realizing subset can depend on that placement.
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
const U N=1u<<25,F=N-1,WIN=1u<<25;
int wt(U x){return __builtin_popcount(x);}
int ix(U x){return __builtin_ctz(x);}
int g[25];U coords[6];
vector<unsigned short> gs;
struct Rep{U m;int w;};
vector<Rep> reps[26];
using Tab=array<array<T,64>,25>;
Clock::time_point deadline;

int add(int a,int b){
    int p=a>>6,r=b>>6;
    return ((p^r)<<6)|((a^b^(p&r))&63);
}
int neg(int a){return a^(a>>6);}
int twice(int a){return a>>6;}
void setup(){
    int A[5]={0,6,5,3,7};
    for(int i=0;i<25;i++){
        g[i]=A[i/5]+8*A[i%5];
        for(int k=0;k<6;k++)if(g[i]>>k&1)coords[k]|=1u<<i;
    }
    gs.resize(N);
    for(U m=1;m<N;m++)gs[m]=add(gs[m&(m-1)],g[ix(m)]<<6);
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
    vector<unsigned char> seen(N);
    for(U m=0;m<N;m++){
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
Tab repairs(int o){
    Tab ans;
    for(auto &r:ans)r.fill(~T(0));
    for(auto a:reps[o]){
        Tab now{};
        int piv[7]={};U comb[7]={},basis[25];int d=0;
        for(U m=a.m;m;m&=m-1){
            int i=ix(m),v=g[i]|64;U y=1u<<i;
            while(v){
                int k=31-__builtin_clz(v);
                if(!piv[k]){piv[k]=v;comb[k]=y;break;}
                v^=piv[k];y^=comb[k];
            }
            if(!v)basis[d++]=y;
        }
        U y=0;
        for(int i=0;i<(1<<d);i++){
            if(i)y^=basis[ix(i)];
            int p=0,c=0;
            for(int k=0;k<6;k++){
                int n=wt(coords[k]&y);
                if(n&1)abort();
                p|=((n>>1)&1)<<k;c|=((n>>2)&1)<<k;
            }
            now[wt(y)/2][p]|=T(1)<<c;
        }
        for(int j=0;j<=24;j++)for(int p=0;p<64;p++)ans[j][p]&=now[j][p];
    }
    // A representative was tested in just one orientation. Intersect all
    // coordinate permutations induced by the two triples and transposition.
    Tab sym=ans;
    array<int,3>a={0,1,2};
    do{array<int,3>b={0,1,2};
        do{for(int t=0;t<2;t++){
            int map[64]={};
            for(int v=0;v<64;v++)for(int i=0;i<3;i++){
                map[v]|=((v>>i)&1)<<(a[i]+3*t);
                map[v]|=((v>>(i+3))&1)<<(b[i]+3*(1-t));
            }
            for(int j=0;j<=o/2;j++)for(int p=0;p<64;p++){
                T v=sym[j][p],good=0;
                for(;v;v&=v-1){
                    int c=__builtin_ctzll(v);
                    if(ans[j][map[p]]>>map[c]&1)good|=T(1)<<c;
                }
                sym[j][p]=good;
            }
        }}while(next_permutation(b.begin(),b.end()));
    }while(next_permutation(a.begin(),a.end()));
    if(!(sym[0][0]&1))abort();
    return sym;
}
bool ok(const Tab& tab,int j,int z){
    if(j<0 || j>24)return false;
    z=neg(z);
    return (tab[j][z>>6]>>(z&63))&1;
}
// For each primary set, compute which individual secondary cells can
// complete a selection together with some primary subset and the odd repair.
// A primary selected cell may contribute either 2 or 4 copies if it is in H
// (same choice on all selected primary cells). All witnesses consume only
// the advertised digits; coincident cells in different layers are allowed.
vector<U> coverage(const Tab& t,bool heavy){
    static U lookup[26][4096];
    for(int n=0;n<=25;n++)for(int z=0;z<4096;z++){
        U allow=0;
        for(int k=1;k<=(heavy?2:1);k++){
            int a=k==1?z:twice(z);
            if(ok(t,24-k*n,a)){allow=WIN;break;}
            for(int b=1;b<=(heavy?1:2);b++){
                int j=24-k*n-b;if(j<0)continue;
                for(int i=0;i<25;i++){
                    int v=b==1?g[i]<<6:g[i];
                    if(ok(t,j,add(a,v)))allow|=1u<<i;
                }
            }
        }
        lookup[n][z]=allow;
    }
    vector<U> out(N);
    for(U m=0;m<N;m++)out[m]=lookup[wt(m)][gs[m]];
    for(U b=1;b<N;b*=2)for(U m=0;m<N;m+=2*b)
        for(U i=0;i<b;i++)out[m+b+i]|=out[m+i];
    return out;
}

T choose(int n,int k){
    if(k<0 || k>n)return 0;
    T v=1;for(int i=1;i<=k;i++)v=v*(n-i+1)/i;return v;
}
struct Joint{
    const vector<U> &other;
    U H;T tries=0,limit;bool incomplete=false;
    bool test(U pool,U X,int left){
        if(!left){
            if(++tries>limit){incomplete=true;return true;}
            return !(other[X]&(H|WIN));
        }
        if(wt(pool)<left)return false;
        while(wt(pool)>=left){
            U b=pool&-pool;pool^=b;
            if(test(pool,X|b,left-1))return true;
        }
        return false;
    }
};
int main(){
    deadline=Clock::now()+chrono::seconds(266);
    setup();
    for(int o=24;o>=0;o-=2){
        if(Clock::now()>deadline)break;
        int b=(90-o)/2;
        Tab t=repairs(o);
        printf("ODD o=%d coarse=%d universal targets by even half-length:",o,b);
        for(int j=0;j<=o/2;j++){
            int n=0;for(T y:t[j])n+=__builtin_popcountll(y);
            printf(" %d",n);
        }
        printf("\n");fflush(stdout);
        auto heavy=coverage(t,true),middle=coverage(t,false);
        for(int h=max(0,(b-25+1)/2);h<=15;h++){
            int x=b-2*h;
            if(x<0 || x>25)continue;
            long long done=0,open=0,capped=0;T tests=0;
            int first=0;U exampleH=0;
            for(auto rec:reps[h]){
                U v=heavy[rec.m],pool=F&~v;
                if((v&WIN) || wt(pool)<x){done+=rec.w;continue;}
                // Spend a bounded amount on a joint incompatibility check.
                // Any budget hit is reported as open, never certified.
                Joint j{middle,rec.m,0,5000};
                if(j.test(pool,0,x)){
                    if(j.incomplete)capped+=rec.w;
                    else if(!first){exampleH=rec.m;first=1;}
                    open+=rec.w;
                }else done+=rec.w;
                tests+=j.tries;
                if((tests&4095)==0 && Clock::now()>deadline){
                    printf("PARTIAL o=%d h=%d tested_H=%lld certified_H=%lld\n",o,h,done+open,done);return 0;
                }
            }
            if(done+open!=(long long)choose(25,h))abort();
            printf("FINE o=%d b=%d h=%d x=%d closedH=%lld unprovedH=%lld budgetH=%lld first_filter_miss_H=%u paired_tests=%llu\n",
                   o,b,h,x,done,open,capped,exampleH,tests);fflush(stdout);
        }
        if(Clock::now()>deadline)break;
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "digits.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    "-march=native", str(p/"digits.cc"), "-o", str(p/"digits")], check=True)
    subprocess.run([str(p/"digits")], check=True, timeout=282)
```
