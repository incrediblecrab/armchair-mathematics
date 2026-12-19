```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# Reuse the completed o=22 proof rather than rerunning the H,X search.
# That proof used ONLY the universal (length, divided-sum) repair table T22
# and a bulk of 34 pairs. At o=20 reserve one pair; at o=18 reserve two.
# If the 22 reserved terms realize T22, the remaining 34 pairs are covered.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=unsigned;
using Clock=chrono::steady_clock;
const U F=(1u<<25)-1;
int wt(U x){return __builtin_popcount(x);}
int ix(U x){return __builtin_ctz(x);}
int g[25],coord[6];
int add(int a,int b){
    int p=a&63,r=b&63,c=a>>6&63,d=b>>6&63;
    int carry=p&r;
    return (p^r)|((c^d^carry)<<6)|
        (((a>>12)^(b>>12)^(c&d)^((c^d)&carry))<<12);
}
int neg(int a){
    int p=a&63,c=a>>6&63;
    return p|((c^p)<<6)|(((a>>12)^(p|c))<<12);
}
struct Rep{U m;int w;};
vector<Rep> reps[26];
void setup(){
    int A[5]={0,6,5,3,7};
    for(int i=0;i<25;i++){
        g[i]=A[i/5]+8*A[i%5];
        for(int j=0;j<6;j++)if(g[i]>>j&1)coord[j]|=1u<<i;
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
    for(U hole=0;hole<=F;hole++){
        int n=wt(hole);
        if((n!=3 && n!=5 && n!=7) || seen[hole])continue;
        int w=0;
        for(auto &z:perms){
            U v=z[0][hole&31]|z[1][hole>>5&31]|z[2][hole>>10&31]|
                z[3][hole>>15&31]|z[4][hole>>20&31];
            if(!seen[v]){seen[v]=1;++w;}
        }
        reps[25-n].push_back({F^hole,w});
    }
}
using T=unsigned long long;
struct Goal{int n,z;};
vector<Goal> goals;
void build_goals(){
    T ans[12][64];for(auto &row:ans)for(auto &v:row)v=~T(0);
    // All labeled 22-subsets, so no orientation assumption enters T22.
    for(int a=0;a<25;a++)for(int b=a+1;b<25;b++)for(int c=b+1;c<25;c++){
        U O=F^(1u<<a)^(1u<<b)^(1u<<c);
        int piv[7]={};U repr[7]={},base[25];int d=0;
        for(U m=O;m;m&=m-1){
            int i=ix(m),v=g[i]|64;U y=1u<<i;
            while(v){
                int j=31-__builtin_clz(v);
                if(!piv[j]){piv[j]=v;repr[j]=y;break;}
                v^=piv[j];y^=repr[j];
            }
            if(!v)base[d++]=y;
        }
        T res[12][64]={};U y=0;
        for(int i=0;i<(1<<d);i++){
            if(i)y^=base[ix(i)];
            int p=0,k=0;
            for(int j=0;j<6;j++){
                int v=wt(y&coord[j]);
                p|=((v>>1)&1)<<j;k|=((v>>2)&1)<<j;
            }
            res[wt(y)/2][p]|=T(1)<<k;
        }
        for(int n=0;n<12;n++)for(int j=0;j<64;j++)ans[n][j]&=res[n][j];
    }
    for(int n=0;n<12;n++)for(int p=0;p<64;p++)for(T w=ans[n][p];w;w&=w-1)
        goals.push_back({2*n,(p<<6)|(__builtin_ctzll(w)<<12)});
    if(goals.size()!=31)abort();
}
struct Recipe{array<int,9> key;int n;};
Recipe query[26][26][31];
vector<vector<U>> witnesses;
vector<int> id;
int intern(int n,int z){
    if(n<0)return 0;
    int &j=id[(n<<18)|z];
    if(!j){j=witnesses.size();witnesses.emplace_back();}
    return j;
}
void make_index(){
    id.resize(26<<18);witnesses.emplace_back();
    for(int i=0;i<=25;i++)for(int j=i;j<=25;j++)for(int k=0;k<31;k++){
        auto &r=query[i][j][k];auto goal=goals[k];
        int z=goal.z;
        for(int a=0;a<=(i<25?2:0);a++){
            int y=z;
            for(int b=0;b<=(j<25?2:0);b++){
                r.key[r.n++]=intern(goal.n-a-b,y);
                if(j<25)y=add(y,neg(g[j]));
            }
            if(i<25)z=add(z,neg(g[i]));
        }
    }
    // Enumerate every squarefree subset once in Gray order, without a
    // 2^25-element array. Store only subsets with a queried signature.
    U y=0;int z=0;
    for(U t=0;t<=F;t++){
        if(t){int i=ix(t);y^=1u<<i;z=add(z,(y>>i&1)?g[i]:neg(g[i]));}
        int k=id[(wt(y)<<18)|z];
        if(k)witnesses[k].push_back(y);
    }
    vector<int>().swap(id);
}
vector<int> last;
vector<unsigned char> value;
int serial=0;
U O;
bool possible(int k){
    if(!k)return false;
    if(last[k]==serial)return value[k];
    last[k]=serial;
    for(U w:witnesses[k])if(!(w&~O))return value[k]=1;
    return value[k]=0;
}
bool dominates(int i,int j){
    if(i>j)swap(i,j);
    for(int k=30;k>=0;k--){
        auto &r=query[i][j][k];bool ok=false;
        for(int t=0;t<r.n;t++)if(possible(r.key[t])){ok=true;break;}
        if(!ok)return false;
    }
    return true;
}
U adj[25];
int cap[25];
int ub(U m){int v=0;for(;m;m&=m-1)v+=cap[ix(m)];return v;}
bool clique(U pool,int need){
    if(need<=0)return true;
    // Partition into independent color classes for a weighted upper bound.
    int bound=0;
    for(U p=pool;p;){
        U a=p;int mx=0;
        while(a){
            int i=ix(a);U b=1u<<i;
            p^=b;a&=~(adj[i]|b);mx=max(mx,cap[i]);
        }
        bound+=mx;
    }
    if(bound<need)return false;
    while(ub(pool)>=need){
        int i=ix(pool);pool^=1u<<i;
        if(clique(pool&adj[i],need-cap[i]))return true;
    }
    return false;
}
int main(){
    auto deadline=Clock::now()+chrono::seconds(264);
    setup();build_goals();make_index();
    last.resize(witnesses.size());value.resize(witnesses.size());
    printf("T22 exactly %zu targets; indexed remainder signatures %zu\n",goals.size(),witnesses.size()-1);
    for(int o:{20,18}){
        long long empty=0,one=0,two=0,open=0;int irep=0,shown=0;
        long long hist[26]={};
        for(auto a:reps[o]){
            if(Clock::now()>deadline){
                printf("PARTIAL o=%d next=%d closed=%lld unresolved=%lld\n",o,irep,empty+one+two,open);return 0;
            }
            ++irep;++serial;O=a.m;
            if(dominates(25,25)){empty+=a.w;continue;}
            U pool=0;
            for(int i=0;i<25;i++)if(!dominates(i,25))pool|=1u<<i;
            hist[wt(pool)]+=a.w;
            int bulk=(90-o)/2;
            if(3*wt(pool)<bulk){one+=a.w;continue;}
            if(o==18){
                for(U e=pool;e;e&=e-1){
                    int i=ix(e);adj[i]=0;cap[i]=dominates(i,i)?1:3;
                }
                for(U e=pool;e;e&=e-1){
                    int i=ix(e);
                    for(U f=e&(e-1);f;f&=f-1){
                        int j=ix(f);if(!dominates(i,j)){adj[i]|=1u<<j;adj[j]|=1u<<i;}
                    }
                }
                if(!clique(pool,bulk)){two+=a.w;continue;}
            }
            open+=a.w;
            if(shown++<4)printf("TRANSFER MISS ONLY o=%d O=%u bad_single_pair_cells=%u\n",o,O,pool);
        }
        printf("DONE o=%d orbits=%d already_dominate=%lld one_pair=%lld two_pairs=%lld unresolved_odd_sets=%lld\n",
               o,irep,empty,one,two,open);
        printf("bad-cell histogram excluding already-dominating placements:");
        for(int i=0;i<=25;i++)if(hist[i])printf(" %d:%lld",i,hist[i]);
        printf("\n");fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "transfer.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    "-march=native", str(p/"transfer.cc"), "-o", str(p/"transfer")], check=True)
    subprocess.run([str(p/"transfer")], check=True, timeout=282)
```
