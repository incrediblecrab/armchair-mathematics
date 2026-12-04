```python
from pathlib import Path
import subprocess
wd = Path("seven_core_z3f2ekf_").resolve()
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
int wt(int x){return __builtin_popcount((unsigned)x);}
int n,G[16];
bool ext(int x,int free,int left){
    if(left==1)return true;
    for(int m=free&G[x];m;m&=m-1){
        int y=__builtin_ctz(m);
        if(ext(y,free&~G[x]&~(1<<y),left-1))return true;
    }
    return false;
}
bool p6(){for(int i=0;i<n;++i)if(ext(i,((1<<n)-1)^(1<<i),6))return true;return false;}
void edge(int x,int y){G[x]|=1<<y;G[y]|=1<<x;}
void base(){
    fill(G,G+16,0);for(int i=0;i<6;++i)edge(i,(i+1)%6);
}
void petal(int i,int h,int t){edge(i,h);for(int j=0;j<6;++j)if(t>>j&1)edge(i,j);}
int rel[2][64][64],act[12][64],cnt[6],foot[14],deg[14],aextra;
long long leaves[7],As[4];vector<int> ts;
int rankmask[64];
bool canon(int m,int off,int subgroup){
    array<int,7> X{},Y{};
    for(int i=0;i<m;i++)X[i]=rankmask[foot[off+i]];
    for(int d=0;d<12;d++)if(subgroup>>d&1){
        for(int i=0;i<m;i++)Y[i]=rankmask[act[d][foot[off+i]]];
        sort(Y.begin(),Y.begin()+m);
        if(lexicographical_compare(Y.begin(),Y.begin()+m,X.begin(),X.begin()+m))return false;
    }
    return true;
}
int stabA;
bool tryadd(int i,int t){
    int d=1+wt(t),need=0;
    for(int j=0;j<i;++j){
        int f=rel[(i>=7)!=(j>=7)][t][foot[j]];
        if(!f)return false;
        if(f==2){
            if(++d>7||deg[j]==7)return false;
            need|=1<<j;
        }
    }
    for(int k=0;k<6;k++)if((t>>k&1)&&cnt[k]==5)return false;
    for(int j=0;j<i;j++)deg[j]+=(need>>j)&1;
    for(int k=0;k<6;k++)cnt[k]+=(t>>k)&1;
    deg[i]=d;foot[i]=t;return true;
}
void undo(int i){
    int t=foot[i];
    for(int j=0;j<i;j++)deg[j]-=rel[(i>=7)!=(j>=7)][t][foot[j]]==2;
    for(int k=0;k<6;k++)cnt[k]-=(t>>k)&1;
}
void gen(int i,int start,int e){
    if(i==7){
        if(!canon(7,0,4095))return;
        aextra=e;++As[e];stabA=0;
        for(int d=0;d<12;d++){
            vector<int>x,y;
            for(int j=0;j<7;j++){x.push_back(foot[j]);y.push_back(act[d][foot[j]]);}
            sort(x.begin(),x.end());sort(y.begin(),y.end());if(x==y)stabA|=1<<d;
        }
        if(tryadd(7,0)){gen(8,0,0);undo(7);}return;
    }
    if(i==14){
        int tot=e+aextra;
        if(e<aextra||tot<3||!canon(7,7,stabA))return;
        if(e==aextra){
            // Swapping sides and applying a dihedral symmetry cannot give a smaller first side.
            array<int,7>x{},y{};
            for(int j=0;j<7;j++)x[j]=rankmask[foot[j]];
            for(int d=0;d<12;d++){
                for(int j=0;j<7;j++)y[j]=rankmask[act[d][foot[j+7]]];
                sort(y.begin(),y.end());if(y<x)return;
                if(y==x){
                    array<int,7> z{},b{};
                    for(int j=0;j<7;j++){z[j]=rankmask[act[d][foot[j]]];b[j]=rankmask[foot[j+7]];}
                    sort(z.begin(),z.end());if(z<b)return;
                }
            }
        }
        leaves[tot]++;return;
    }
    int last=i<7?6:13, budget=i<7?3:6-aextra;
    for(int k=start;k<(int)ts.size();k++){
        int t=ts[k],cost=wt(t)-2;
        if(e+(last-i+1)*cost>budget)break;
        if(tryadd(i,t)){gen(i+1,k,e+cost);undo(i);}
    }
}
int main(){
    for(int t=0;t<64;t++)for(int d=0;d<12;d++)
        for(int j=0;j<6;j++)if(t>>j&1)act[d][t]|=1<<((d%6+(d<6?j:6-j))%6);
    vector<int> all={0};
    for(int t=1;t<64;t++){
        base();n=8;petal(7,6,t);
        if(!p6()){assert(wt(t)>=2);ts.push_back(t);all.push_back(t);}
    }
    sort(ts.begin(),ts.end(),[](int a,int b){return wt(a)==wt(b)?a<b:wt(a)<wt(b);});
    for(int j=0;j<(int)ts.size();j++)rankmask[ts[j]]=j+1;
    for(int cross=0;cross<2;cross++)for(int t:all)for(int s:all){
        base();n=10;petal(8,6,t);petal(9,6+cross,s);
        if(!p6())rel[cross][t][s]|=1;
        edge(8,9);if(!p6())rel[cross][t][s]|=2;
    }
    assert(tryadd(0,0));gen(1,0,0);
    printf("nonempty cycle footprints %zu\n",ts.size());
    for(int i=0;i<=3;i++)printf("canonical first sides at excess %d: %lld\n",i,As[i]);
    for(int i=3;i<=6;i++)printf("paired footprint orbits after degree and all 2-petal P6 constraints, e=%d: %lld\n",i,leaves[i]);
}
'''
(wd/"cycle.cpp").write_text(src)
subprocess.run(["c++","-O3","-std=c++17","-o",str(wd/"cycle"),str(wd/"cycle.cpp")],check=True)
subprocess.run([str(wd/"cycle")],check=True)
```
