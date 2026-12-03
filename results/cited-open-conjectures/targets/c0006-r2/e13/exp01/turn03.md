```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Enumerate in ORIGINAL order. If z core vertices precede the anchor,
# [z,20) is the prefix of the cyclic rank word and [0,z) its suffix.
# For consecutive ranks Hall gives a forward matching: otherwise a vertex
# cover of <=3 in their red bipartite graph leaves a blue clique of >=5.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
using namespace std;
using U=uint32_t;
using L=long long;
constexpr int R=5, M=20;
int h[R],cnt[R],w[M],z;
U adj[M];
L cores[21]={}, pairwise_only[21]={},branches[16]={}, placements[16]={};
L bounded[16]={},bounded_places[16]={}, total_words=0;
long long choose(int n,int k){
    if(k<0||k>n) return 0;
    long long t=1;
    for(int i=1;i<=k;i++) t=t*(n-i+1)/i;
    return t;
}
inline int pop(U p){return __builtin_popcount(p);}
void record(){
    ++cores[z];
    int excess=0;
    for(int i=0;i<M;i++)
        excess+=max(0,pop(adj[i])-(i<z?6:5));
    for(int a=max(1,z+1);a<=min(15,z+6);a++){
        int pre=a-1-z;
        L ways=choose(a-1,pre)*choose(26-a,5-pre);
        ++branches[a]; placements[a]+=ways;
        // The compulsory inversion edges and equal-rank edges are all
        // inside the core. The 5 other vertices are blue to the anchor.
        if(excess<=15-a){
            ++bounded[a]; bounded_places[a]+=ways;
        }
    }
}
void dfs(int i,U used){
    if(i==M){record();return;}
    for(int r=0;r<R;r++){
        if(cnt[r]>=(i<z?h[r]:4)) continue;
        ++cnt[r];
        bool ok=true;
        for(int s=1;s<R;s++){
            int left=cnt[s-1]-h[s-1],right=cnt[s]-h[s];
            // Before the anchor, prepend the already-determined rank
            // totals of the cyclic prefix (4-h). After it, start at 0.
            if(left<right){ok=false;break;}
        }
        if(ok){
            U p=0;
            for(int j=0;j<i;j++)
                if((j<z && i>=z)?w[j]<=r:w[j]>=r) p|=1u<<j;
            // "used" marks rows previously nonlast in some column.
            if(!p || !((p&(p-1))&used)){
                w[i]=r;adj[i]=p;
                for(U q=p;q;q&=q-1) adj[__builtin_ctz(q)]|=1u<<i;
                U next=used;
                if(p) next|=p^(1u<<(31-__builtin_clz(p)));
                dfs(i+1,next);
                for(U q=p;q;q&=q-1) adj[__builtin_ctz(q)]^=1u<<i;
                adj[i]=0;
            }
        }
        --cnt[r];
    }
}
void hist(int r,int low){
    if(r==R){
        z=0; for(int x:h) z+=x;
        dfs(0,0);return;
    }
    for(h[r]=low;h[r]<=4;h[r]++) hist(r+1,h[r]);
}
// Independent two-clique projection enumeration, also test the incremental
// forbidden-pattern check against literal ordered five-sets on those graphs.
void pair_audit(){
    int acc[9]={}, raw=0;
    for(int mask=0;mask<256;mask++) if(pop(mask)==4){
        int balance=0;bool ballot=true;
        for(int i=0;i<8;i++){balance+=(mask>>i&1)?-1:1;if(balance<0) ballot=false;}
        if(!ballot)continue;
        for(int cut=0;cut<=8;cut++){
            bool b[8][8]={};bool direct=true,ok=true;U used=0;++raw;
            for(int j=0;j<8;j++){
                U p=0;
                for(int i=0;i<j;i++){
                    int u=(cut+i)%8,v=(cut+j)%8;
                    int x=(mask>>u)&1,y=(mask>>v)&1;
                    if(u>v){swap(x,y);}
                    if(x>=y){b[i][j]=true;p|=1u<<i;}
                }
                if((p&(p-1))&used) ok=false;
                if(p) used|=p^(1u<<(31-__builtin_clz(p)));
            }
            for(int a=0;a<8;a++)for(int x=a+1;x<8;x++)
            for(int c=x+1;c<8;c++)for(int d=c+1;d<8;d++)
            for(int e=d+1;e<8;e++)if(b[a][e]&&b[x][e]&&b[x][d]&&b[c][d])direct=false;
            assert(ok==direct);acc[cut]+=ok;
        }
    }
    printf("two-rank audit: %d word/cut pairs; valid by cyclic cut:",raw);
    for(int x:acc) printf(" %d",x);puts("");
}
int main(){
    pair_audit();hist(0,0);
    printf("globally threshold-feasible cores by number z preceding anchor:");
    for(L x:cores){printf(" %lld",x);total_words+=x;}puts("");
    printf("total cores %lld\n",total_words);
    puts("first-degree-5 anchor | cores | placements | cores within degree budget | placements within degree budget");
    for(int a=1;a<=15;a++)printf("%d %lld %lld %lld %lld\n",a,branches[a],placements[a],bounded[a],bounded_places[a]);
}
'''
with TemporaryDirectory(prefix="rank_core_") as tmp:
    tmp=Path(tmp)
    (tmp/"core.cpp").write_text(src)
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc, "C++ compiler unavailable"
    subprocess.run([cc,"-std=c++17","-O3",str(tmp/"core.cpp"),"-o",str(tmp/"core")],check=True)
    subprocess.run([str(tmp/"core")],check=True,timeout=270)
```
