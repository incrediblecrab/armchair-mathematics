```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil, time
import networkx as nx

# Seven-vertex remainder: start from an entire red 13-clique, not an
# arbitrary prefix. Compute ALL legal gaps for ALL remaining types.
# If a type has only one legal gap, all its remaining twins must go there
# (later types may still be inserted between them).
A,B,C = "GhI[aS","JhGc{qOPYX?","KhGc{iWcAHhI"
models = [
 (1,A,[5,5,5,5,2,2,6,2],195),
 (3,B,[5,5,5,4,1,2,2,1,5,1,1],190),
 (4,B,[5,5,5,4,2,1,2,1,5,1,1],190),
 (14,B,[5,5,5,4,1,2,2,5,1,1,1],190),
 (17,B,[5,5,5,4,1,2,5,1,2,1,1],193),
 (29,C,[5,5,5,4,2,1,3,2,1,2,1,1],191),
 (30,C,[5,5,5,4,2,1,3,2,1,2,1,1],190)
]
# Use only weights unambiguously printed in run 3.
models=models[:5]
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
using namespace std;
using Clock=chrono::steady_clock;
using U=uint32_t;
using Word=array<int,32>;
int h,weight[16],redm[16],remn[16],seconds;
long long choosev[33][33],nodes,dead,forced,seeds,denom;
bool hit,timeout;
Clock::time_point start;
int deep;
int red(int a,int b){return redm[a]>>b&1;}
int pc(U x){return __builtin_popcount(x);}
int bit(U x){return __builtin_ctz(x);}
bool avoid(const Word &w,int n){
    int R[32]={};
    for(int j=0;j<n;++j){
        R[j]=1; int L=1;
        for(int i=j-1;i>=0;--i)if(red(w[i],w[j])){
            int x=R[i],y=L;
            if(max(x,y)>=13)return false;
            R[i]=max(x,1+y);L=max(y,1+x);
        }
    }
    return true;
}
void gaps(const Word& w,int n,U *dom){
    int L[32][32],R[32][32],ol[32][33],orr[33][32];
    for(int j=0;j<n;++j){
        L[j][j]=R[j][j]=1;
        for(int i=j-1;i>=0;--i){
            int x=R[i][j-1],y=L[i+1][j],z=red(w[i],w[j]);
            L[i][j]=z?max(y,1+x):y;
            R[i][j]=z?max(x,1+y):x;
        }
    }
    // orr[g][r]: extra OUTWARD steps before right endpoint r, with the
    // next vertex chosen from [0,g). ol[l][g] is its left-right mirror.
    for(int i=0;i<n;++i){
        ol[i][n]=0;
        for(int j=n-1;j>=i;--j){
            int o=i?orr[i-1][j]:0;
            if(i && red(w[i-1],w[j]))o=max(o,1+ol[i-1][j+1]);
            orr[i][j]=o;
            if(j>i)ol[i][j]=max(ol[i][j+1],red(w[i],w[j])?1+o:0);
        }
    }
    fill(dom,dom+h,0);
    int active=0;for(int t=0;t<h;++t)if(remn[t])active|=1<<t;
    for(int g=0;g<=n;++g){
        int bad=0;
        for(int side=0;side<2;++side){
            int at[14]={};at[0]=(1<<h)-1;
            for(int j=side?g-1:g;side?j>=0:j<n;side?--j:++j){
                int m=redm[w[j]],o=side?ol[j][g]:orr[g][j];
                // x lies between its outward and inward neighbors in the
                // TRAVERSAL. If x is a left endpoint these neighbors are
                // both on its right, the outward neighbor farther away.
                bad|=m&at[max(0,12-o)];
                int in=side?R[j][g-1]:L[g][j];
                if(in>=13)bad|=m;
                for(int k=1;k<=in;++k)at[k]|=m;
            }
        }
        for(U v=active&~bad;v;v&=v-1)dom[bit(v)]|=U(1)<<g;
    }
}
Word ins(const Word& w,int n,int t,int g,int k){
    Word v=w;
    for(int j=n-1;j>=g;--j)v[j+k]=v[j];
    fill(v.begin()+g,v.begin()+g+k,t);
    return v;
}
void dfs(const Word& w,int n,int fixed=-1,int lo=0){
    ++nodes;deep=max(deep,n);
    if((nodes&4095)==0 && chrono::duration<double>(Clock::now()-start).count()>seconds){
        timeout=true;return;
    }
    if(n==32){
        if(!avoid(w,32))abort();
        printf("WORD");for(int x:w)printf(" %d",x);puts("");hit=true;return;
    }
    U dom[16];gaps(w,n,dom);
    int t=-1;long long best=1LL<<60;
    for(int a=0;a<h;++a)if(remn[a]){
        if(a==fixed)dom[a]&=(~U(0)<<lo);
        int q=pc(dom[a]);
        if(!q){++dead;return;}
        long long cost=choosev[q+remn[a]-1][remn[a]];
        if(fixed<0 && (cost<best || (cost==best && remn[a]>remn[t]))){
            best=cost;t=a;
        }
    }
    if(fixed>=0)t=fixed;
    if(pc(dom[t])==1){
        int k=remn[t],g=bit(dom[t]);auto v=ins(w,n,t,g,k);
        if(k>1 && !avoid(v,n+k)){++dead;return;}
        ++forced;remn[t]=0;dfs(v,n+k);remn[t]=k;return;
    }
    --remn[t];
    for(U v=dom[t];v;v&=v-1){
        int g=bit(v);
        dfs(ins(w,n,t,g,1),n+1,remn[t]?t:-1,g+1);
        if(hit||timeout)break;
    }
    ++remn[t];
}
int main(){
    if(scanf("%d%d",&h,&seconds)!=2)return 1;
    for(int i=0;i<h;++i)if(scanf("%d",weight+i)!=1)return 1;
    for(int i=0;i<h;++i)if(scanf("%d",redm+i)!=1)return 1;
    for(int n=0;n<=32;++n){choosev[n][0]=choosev[n][n]=1;
        for(int i=1;i<n;++i)choosev[n][i]=choosev[n-1][i]+choosev[n-1][i-1];}
    // Check that the faster gap computation and direct insertion agree.
    mt19937 gen(781);
    Word tests={};
    for(int z=0;z<80;++z){
        int n=6+gen()%20;
        for(int i=0;i<n;++i)tests[i]=gen()%h;
        if(!avoid(tests,n))continue;
        fill(remn,remn+h,1);
        U d[16];gaps(tests,n,d);
        for(int t=0;t<h;++t)for(int g=0;g<=n;++g)
            if(bool(d[t]>>g&1)!=avoid(ins(tests,n,t,g,1),n+1))abort();
    }
    int K=0;denom=1LL<<60;
    for(int m=1;m<(1<<h);++m){
        int size=0;long long ways=1;bool ok=true;
        for(int i=0;i<h;++i)if(m>>i&1){
            if((m&redm[i])!=m){ok=false;break;}
            size+=weight[i];ways*=choosev[size][weight[i]];
        }
        if(ok && size==13 && ways<denom){K=m;denom=ways;}
    }
    if(!K)return 2;
    Word w={};int n=0;
    for(int i=0;i<h;++i){
        remn[i]=weight[i];
        if(K>>i&1){fill(w.begin()+n,w.begin()+n+weight[i],i);n+=weight[i];remn[i]=0;}
    }
    start=Clock::now();
    do{
        if(lexicographical_compare(w.rend()-13,w.rend(),w.begin(),w.begin()+13))continue;
        dfs(w,13);if(timeout||hit)break;++seeds;
    }while(next_permutation(w.begin(),w.begin()+13));
    printf("status=%s rawSeedOrders=%lld finishedSeedOrdersUpToReversal=%lld nodes=%lld emptyOrOverfull=%lld forcedBatches=%lld deepest=%d\n",
           hit?"WITNESS":timeout?"PARTIAL":"EXHAUSTED",denom,seeds,nodes,dead,forced,deep);
}
'''
def verify(G,wt,w):
    assert [w.count(t) for t in range(len(wt))]==wt
    blue=lambda i,j:G.has_edge(w[i],w[j])
    L=[[1]*32 for _ in w];R=[[1]*32 for _ in w]
    for d in range(1,32):
        for i in range(32-d):
            j=i+d;x,y=R[i][j-1],L[i+1][j]
            L[i][j],R[i][j]=(y,x) if blue(i,j) else (max(y,x+1),max(x,y+1))
    ranks=(max(map(max,L)),max(map(max,R)))
    triangles=sum(blue(i,j) and blue(i,k) and blue(j,k) for i,j,k in combinations(range(32),3))
    mask=sum(int(blue(i,j))<<k for k,(i,j) in enumerate(combinations(range(32),2)))
    print("ordered blue mask",hex(mask),"ranks",ranks,"blue triangles",triangles,flush=True)
    assert max(ranks)<=13 and triangles==0

with TemporaryDirectory() as td:
    exe=Path(td)/"test"
    subprocess.run([shutil.which("g++") or "clang++","-x","c++","-","-std=c++17","-O3","-o",str(exe)],
                   input=src,text=True,check=True)
    for no,g6,wt,e in models:
        G=nx.from_graph6_bytes(g6.encode()); h=len(G)
        assert len(wt)==h and sum(wt)==32 and sum(wt[i]*wt[j] for i,j in G.edges)==e
        red=[sum(1<<j for j in G if not G.has_edge(i,j)) for i in G]
        print("seven-case graph",no,"e",e,flush=True)
        s=subprocess.check_output([str(exe)],input=" ".join(map(str,[h,50,*wt,*red])),text=True)
        print(s,end="",flush=True)
        words=[line for line in s.splitlines() if line.startswith("WORD")]
        if words:
            verify(G,wt,list(map(int,words[0].split()[1:])));break
```
