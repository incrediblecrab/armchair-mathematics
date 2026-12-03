```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint32_t;
using L=int64_t;
inline U bit(int i){return U(1)<<i;}
inline int low(U x){return __builtin_ctz(x);}
inline int high(U x){return 31-__builtin_clz(x);}
inline int pop(U x){return __builtin_popcount(x);}
struct G{
    int n=0,v=-1;
    array<int,26> rank{};
    array<U,26> B{},D{};
    void blue(int i,int j){B[i]|=bit(j);B[j]|=bit(i);}
    void red(int i,int j){D[i]|=bit(j);D[j]|=bit(i);}
};
G insert(const G&g,int at){
    G h;h.n=g.n+1;h.v=g.v+(g.v>=at);
    auto lift=[&](U x){U m=bit(at)-1;return (x&m)|((x&~m)<<1);};
    for(int i=0;i<g.n;i++){
        int j=i+(i>=at);h.B[j]=lift(g.B[i]);h.D[j]=lift(g.D[i]);h.rank[j]=g.rank[i];
    }
    h.rank[at]=-1;h.blue(at,h.v);return h;
}
int w[20],histogram[5],cnt[5],z;
L cores[21]{}, single[21]{}, pair_est[21]{}, place_est[16]{}, deadcore=0;
L depth[8]{},closed[8]{},finals=0,n_sample=0;
L choose(int n,int k){
    if(k<0 || k>n) return 0;
    L t=1;for(int i=1;i<=k;i++) t=t*(n-i+1)/i;return t;
}
G make_core(){
    G g;g.n=21;g.v=z;g.rank[z]=-2;
    for(int i=0;i<20;i++){
        int u=i+(i>=z);g.rank[u]=w[i];g.red(u,z);
        for(int j=0;j<i;j++){
            int t=j+(j>=z);
            if((j<z && i>=z)?w[j]<=w[i]:w[j]>=w[i])g.blue(t,u);
        }
    }
    return g;
}
// Return 0 for consistent fixed point; otherwise give the contradiction type.
int closeg(G&g){
    const U all=bit(g.n)-1;
    int groups[5][4]{},sz[5]{};
    for(int i=0;i<g.n;i++) if(g.rank[i]>=0){
        int r=g.rank[i];groups[r][sz[r]++]=i;
    }
    for(;;){
        int lo[26],hi[26];U pred[26];
        for(int i=0;i<g.n;i++){lo[i]=-1;hi[i]=g.n;}
        for(int j=0;j<g.n;j++){
            U p=pred[j]=g.B[j]&(bit(j)-1);
            if(!p)continue;
            for(U q=p&(p-1);q;q&=q-1)lo[low(q)]=j;
            for(U q=p^bit(high(p));q;q&=q-1)hi[low(q)]=min(hi[low(q)],j);
        }
        for(int i=0;i<g.n;i++)if(lo[i]>hi[i])return 1;
        bool changed=false;
        for(int j=0;j<g.n;j++){
            U p=pred[j];if(!p)continue;
            int first=low(p),last=high(p);
            for(U q=(bit(j)-1)&~(p|g.D[j]);q;q&=q-1){
                int i=low(q);
                if((first<i && hi[i]<j)||(i<last && lo[i]>j)
                   ||(i<first && hi[first]<j)||(last<i && lo[last]>j)){
                    g.red(i,j);changed=true;
                }
            }
        }
        for(int r=0;r<5;r++)for(int s=r+1;s<5;s++){
            int perm[4]={0,1,2,3},nmatch=0;
            unsigned must=65535;
            do{
                unsigned m=0;bool ok=true;
                for(int k=0;k<4;k++){
                    if(g.B[groups[r][k]]&bit(groups[s][perm[k]])){ok=false;break;}
                    m|=1u<<(4*k+perm[k]);
                }
                if(ok){must&=m;nmatch++;}
            }while(next_permutation(perm,perm+4));
            if(!nmatch)return 2;
            for(;must;must&=must-1){
                int p=low(must),i=groups[r][p/4],j=groups[s][p%4];
                if(!(g.D[i]&bit(j))){g.red(i,j);changed=true;}
            }
        }
        // Every cyclically increasing red six-edge path forces its chord blue.
        // Vertices are indexed by their cyclic offset from i only in this DP.
        for(int i=0;i<g.n;i++){
            U after=(all&~(bit(i+1)-1)), before=bit(i)-1;
            U q=g.D[i];
            for(int t=1;t<6 && q;t++){
                U next=0;
                for(U u=q;u;u&=u-1){
                    int j=low(u);U later=~(bit(j+1)-1);
                    later=j>i?((later&after)|before):(later&before);
                    next|=g.D[j]&later;
                }
                q=next;
            }
            if(q&g.D[i])return 3;
            for(q&=~g.B[i];q;q&=q-1){g.blue(i,low(q));changed=true;}
        }
        // All remaining inserted vertices will be blue to the anchor.
        int rem=26-g.n;
        for(int i=0;i<g.n;i++)if(i!=g.v){
            int need=5+(i<g.v);
            if(25-pop(g.D[i])<need)return 4;
            if(25-pop(g.D[i])==need){
                U q=all&~(g.D[i]|g.B[i]|bit(i));
                if(q)changed=true;
                for(;q;q&=q-1)g.blue(i,low(q));
            }
        }
        // A final degree-5 anchor is first, so total blue degree at least
        // 130 + final anchor index (zero-based). Existing forced excess
        // beyond per-vertex lower bounds can never disappear.
        int excess=0;
        for(int i=0;i<g.n;i++)excess+=max(0,pop(g.B[i])-(i==g.v?5:5+(i<g.v)));
        if(130+g.v+excess>144)return 5;
        if(!changed)return 0;
    }
}
L reasons[6]{}, s_reasons[6]{};
void sample(const G&g,int lower,int k){
    if(k==5){++finals;return;}
    for(int at=lower;at<=g.n;at++){
        G h=insert(g,at);if(h.v>14)continue;
        ++depth[k+1];int ret=closeg(h);
        if(ret){++closed[k+1];++reasons[ret];}
        else sample(h,at+1,k+1);
    }
}
void record(){
    ++cores[z];if(z>14)return;
    G g=make_core();
    if(closeg(g)){deadcore++;return;}
    int l=0,r=0;
    for(int at=0;at<=21;at++){
        G h=insert(g,at);
        if(h.v>14)continue;
        int ret=closeg(h);
        ++s_reasons[ret];
        if(!ret){single[z]++;if(at<=z)++l;else ++r;}
    }
    pair_est[z]+=choose(l+r+1,2);
    for(int pre=0;pre<=5;pre++){
        int a=z+pre+1;if(a>15)continue;
        L lb=pre==0?1:choose(l+pre-1,pre);
        L rb=pre==5?1:choose(r+4-pre,5-pre);
        place_est[a]+=lb*rb;
    }
    // A small exhaustive insertion-tree pilot. Every placement is generated
    // once, including repeated use of a gap. No untested leaf is called UNSAT.
    static int perz[21]{};
    if((z==0 || z==7 || z==14) && perz[z]++==0){
        L f0=finals,d0=depth[5];
        sample(g,0,0);n_sample++;
        printf("pilot z=%d word=",z);for(int x:w)printf("%d",x);
        printf(" full closure attempts %lld consistent %lld\n",
               (long long)(depth[5]-d0),(long long)(finals-f0));fflush(stdout);
    }
}
void dfs(int i,U used){
    if(i==20){record();return;}
    for(int r=0;r<5;r++){
        if(cnt[r]>=(i<z?histogram[r]:4))continue;
        ++cnt[r];bool ok=true;
        for(int s=1;s<5;s++)if(cnt[s-1]-histogram[s-1]<cnt[s]-histogram[s])ok=false;
        if(ok){
            U p=0;for(int j=0;j<i;j++)if((j<z && i>=z)?w[j]<=r:w[j]>=r)p|=bit(j);
            if(!((p&(p-1))&used)){
                w[i]=r;dfs(i+1,used|(p?p^bit(high(p)):0));
            }
        }--cnt[r];
    }
}
void hist(int r,int base){
    if(r==5){z=0;for(int x:histogram)z+=x;dfs(0,0);return;}
    for(histogram[r]=base;histogram[r]<=4;histogram[r]++)hist(r+1,histogram[r]);
}
int main(){
    hist(0,0);L total=0;for(L x:cores)total+=x;assert(total==1485);
    printf("dead unextended cores %lld; viable single gaps by z:",(long long)deadcore);
    for(int i=0;i<=14;i++)printf(" %lld",(long long)single[i]);puts("");
    printf("single gap closure counts [survive,threshold,matching,cycle,degree,budget]:");
    for(L x:s_reasons)printf(" %lld",(long long)x);puts("");
    printf("placement upper bounds after single-gap filtering by first anchor:");
    for(int i=1;i<=15;i++)printf(" %lld",(long long)place_est[i]);puts("");
    printf("pilot depths attempted/closed:");
    for(int i=1;i<=5;i++)printf(" %lld/%lld",(long long)depth[i],(long long)closed[i]);puts("");
    printf("pilot closure reasons:");for(L x:reasons)printf(" %lld",(long long)x);puts("");
}
'''
with TemporaryDirectory(prefix="threshold_extend_") as tmp:
    tmp=Path(tmp)
    (tmp/"main.cpp").write_text(src)
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-std=c++17","-O3",str(tmp/"main.cpp"),"-o",str(tmp/"main")],check=True)
    subprocess.run([str(tmp/"main")],check=True,timeout=275)
```
