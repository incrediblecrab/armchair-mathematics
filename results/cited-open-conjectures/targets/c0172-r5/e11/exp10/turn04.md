```python
from itertools import combinations
from pathlib import Path
import tempfile, subprocess, shutil

A=((0,1,12),(1,2,3),(1,3,4),(1,4,10),(1,10,13),(1,12,13),
   (5,6,13),(5,11,12),(5,12,13),(6,7,8),(6,8,13),(8,9,10),(8,10,13))
B=((0,1,11),(0,11,12),(1,2,11),(2,3,13),(2,11,13),(3,4,8),
   (3,6,7),(3,6,13),(3,7,8),(4,8,10),(5,6,13),(5,11,13),(8,9,10))
seams={(i,i+1) for i in (0,1,2,3,5,6,7,8)}
def edges(fs):
    return {tuple(sorted(e)) for f in fs for e in combinations(f,2)}
assert {e for e in edges(A)&edges(B) if max(e)<10}==seams
marks=[tuple(f for f in fs if not set(f)&bad) for fs,bad in
       [(A,{1,2,6,7,11,12}),(B,{1,2,6,7})]]
print("A,B marks (private labels 10=a,11=b,12=c,13=h on each side)",marks,flush=True)
def ini(x):
    return '{'+','.join(ini(i) if isinstance(i,(list,tuple)) else str(i) for i in x)+'}'
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
using ll=long long;
int F[2][13][3]=FACES;
int marked[2][13]=MARKED;
int deg[2][14], adj[2][14][14], demand[10], color[14];
int pop(int x){return __builtin_popcount((unsigned)x);}
struct Row{array<unsigned char,10> m; int a;};
vector<Row> R[2][4];
ll total[8], traces[8],stab[8],ntrace=0,named=0,spectrum[5];
ll nsep=0, nhole=0, njoint=0;
array<ll,8> best[3];
array<int,10> arg[3]; bool found[3];
int bestweight[3];
void rows(int s){
    for(auto& r:R[s])r.clear();
    for(int t=0;t<256;t++){
        int z=t;
        for(int i=10;i<14;i++){color[i]=z%4;z/=4;}
        int m[14]={}; bool ok=true;
        for(int j=0;j<13;j++)if(marked[s][j]){
            int *f=F[s][j], mask=0;
            for(int k=0;k<3;k++)mask|=1<<color[f[k]];
            if(pop(mask)!=3){ok=false;break;}
            for(int k=0;k<3;k++)m[f[k]]|=15^mask;
        }
        if(!ok)continue;
        for(int i=0;i<14;i++){
            for(int j=0;j<deg[s][i];j++)m[i]|=1<<color[adj[s][i][j]];
            if(i>=11 && pop(m[i])<min(3,deg[s][i])){ok=false;break;}
        }
        if(!ok)continue;
        Row row;
        for(int i=0;i<10;i++)row.m[i]=m[i];
        row.a=color[10];
        for(int c=0;c<4;c++)
            if(pop(m[10]|(1<<c))>=3)R[s][c].push_back(row);
    }
}
void trace(int used){
    rows(0); rows(1);
    int w=1;
    for(int i=0;i<used;i++)w*=4-i;
    ntrace++; named+=w;
    array<ll,8> cnt={}; bool can[8]={};
    for(int c=0;c<4;c++)for(auto& x:R[0][c])for(auto& y:R[1][c]){
        int p=1,q=1;
        for(int i=0;i<10;i++){
            int m=x.m[i]|y.m[i];
            if(i==4||i==9)m|=1<<c;
            if(pop(m)<demand[i]){if(i<5)p=0;else q=0;}
        }
        int k=pop((1<<x.a)|(1<<y.a)|(1<<color[4])|(1<<color[9]));
        int z=p+2*q+4*(k>=3);
        cnt[z]++;
        if(p&&q)spectrum[k]+=w;
    }
    for(int i=0;i<8;i++){
        total[i]+=w*cnt[i];
        for(int j=0;j<8;j++)if((i&j)==i && cnt[j])can[i]=true;
        if(can[i]){traces[i]+=w;stab[i]++;}
    }
    bool cond[3]={can[1]&&can[2]&&!can[3],can[3]&&!can[7],
                  can[3]&&can[5]&&can[6]&&!can[7]};
    nsep+=w*cond[0];nhole+=w*cond[1];njoint+=w*cond[2];
    for(int i=0;i<3;i++)if(cond[i]){
        // Prefer a trace where all three pairs of tests have many witnesses.
        int quality=i==0?min(cnt[1]+cnt[5],cnt[2]+cnt[6]):
                    i==1?cnt[3]:min({cnt[3],cnt[5],cnt[6]});
        if(!found[i]||quality>bestweight[i]){
            found[i]=true;bestweight[i]=quality;best[i]=cnt;
            copy(color,color+10,arg[i].begin());
        }
    }
}
void dfs(int i,int used){
    if(i==10){trace(used);return;}
    for(int c=0;c<=min(3,used);c++){color[i]=c;dfs(i+1,max(used,c+1));}
}
int main(){
    for(int s=0;s<2;s++){
        bool edge[14][14]={};
        for(auto& f:F[s])for(int i:f)for(int j:f)if(i!=j)edge[i][j]=true;
        for(int i=0;i<14;i++)for(int j=0;j<14;j++)
            if(edge[i][j])adj[s][i][deg[s][i]++]=j;
    }
    for(int i=0;i<10;i++){
        int common=(i%5==0||i%5==4)?1:2;
        demand[i]=min(3,deg[0][i]+deg[1][i]-common+(i==4||i==9));
    }
    dfs(0,0);
    printf("canonical and named seam traces: %lld %lld\n",ntrace,named);
    assert(named==(1<<20));
    printf("bitmask 1=P passes 2=Q passes 4=hole passes; others local throughout\n");
    for(int i=0;i<8;i++)printf("%d: named_core_maps_exactly=%lld named_traces_allowing_at_least=%lld canonical_traces_allowing_at_least=%lld\n",i,total[i],traces[i],stab[i]);
    printf("with both seams passed, core maps by number of colors at hole:");
    for(int i=1;i<=4;i++)printf(" %lld",spectrum[i]);puts("");
    printf("named traces: separate seams possible but not jointly %lld; both seams possible but never with hole %lld; all pairs of tests possible but not all three %lld\n",nsep,nhole,njoint);
    for(int i=0;i<3;i++)if(found[i]){
        printf("conditional example type %d: ",i);
        for(int c:arg[i])printf("%d",c);
        printf("; core assignments for this fixed named trace by exact mask:");
        for(auto k:best[i])printf(" %lld",k);puts("");
    }
}
'''
src=src.replace("FACES",ini((A,B))).replace("MARKED",ini([[int(f in m) for f in fs] for fs,m in zip((A,B),marks)]))
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"test.cc").write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3",str(p/"test.cc"),"-o",str(p/"test")],check=True)
    subprocess.run([str(p/"test")],check=True)
```
