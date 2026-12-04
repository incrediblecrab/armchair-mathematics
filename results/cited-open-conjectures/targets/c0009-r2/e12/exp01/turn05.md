```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil, time
import networkx as nx

A,B,C,D = "GhI[aS","JhGc{qOPYX?","KhGc{iWcAHhI","JhGc{iWPIQ?"
models=[
(A,[5,5,5,5,2,2,6,2]),(B,[5,5,5,5,1,1,1,1,6,1,1]),
(B,[5,5,5,4,1,2,2,1,5,1,1]),(B,[5,5,5,4,2,1,2,1,5,1,1]),
(B,[5,5,5,1,5,1,1,6,1,1,1]),(B,[5,5,5,2,4,1,1,6,1,1,1]),
(B,[5,5,5,3,3,1,1,5,2,1,1]),(B,[5,5,5,3,3,1,2,4,2,1,1]),
(B,[5,5,5,3,3,1,3,3,2,1,1]),(B,[5,5,5,3,2,2,3,3,2,1,1]),
(B,[5,5,5,4,1,2,2,4,2,1,1]),(B,[5,5,5,4,1,2,3,3,2,1,1]),
(B,[5,5,5,4,1,2,3,4,1,1,1]),(B,[5,5,5,4,1,2,2,5,1,1]),
(B,[5,5,5,4,1,2,4,3,1,1,1]),(B,[5,5,5,4,1,2,5,2,1,1,1]),
(B,[5,5,5,4,1,2,5,1,2,1,1,1]),(B,[5,5,5,4,1,2,4,2,2,1,1]),
(C,[5,5,5,4,2,1,4,1,1,2,1,1]),(C,[5,5,5,4,2,1,4,1,2,1,1,1]),
(D,[5,5,5,4,2,1,4,1,3,1,1]),(D,[5,5,5,5,1,1,4,1,3,1,1]),
(C,[5,5,5,5,1,1,4,1,2,1,1,1]),(C,[5,5,5,5,1,1,4,1,1,2,1,1]),
(C,[5,5,5,5,1,1,3,2,1,2,1,1]),(C,[5,5,5,5,1,1,3,2,2,1,1,1]),
(D,[5,5,5,5,1,1,3,2,3,1,1]),(D,[5,5,5,4,2,1,3,2,3,1,1]),
(C,[5,5,5,4,2,1,3,2,2,1,1,1]),(C,[5,5,5,4,2,1,3,2,1,2,1,1])]

# For every submultiset S and specified first type a, compute a lower
# bound f(S,a) on the least-first anchored rank in ANY avoiding order.
# Reversal gives the same bound for the greatest-first rank ending at a.
# Choosing the other endpoint b invokes f(S-b,a), f(S-a,b). We may
# underestimate because the minimizing orders of the children can differ;
# an impossibility in this relaxed DP is nevertheless a rigorous exclusion.
# Then tighten using the exact same recurrence through every interval
# whose two endpoints have already been assigned by outside-in insertion.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <vector>
using namespace std;
using Row=array<unsigned char,12>;
using Clock=chrono::steady_clock;
int h,id,tot[12],redm[12],stride[12],full,remn[12],w[32],budget,deep;
vector<Row> f;
long long tries,limit;
bool cutoff,hit;
int red(int a,int b){return redm[a]>>b&1;}
int bit(int x){return __builtin_ctz((unsigned)x);}
void dp(){
    f.assign(full+1,{});
    int cnt[12]={};
    for(int s=1;s<=full;++s){
        for(int a=0;a<h;++a){if(++cnt[a]<=tot[a])break;cnt[a]=0;}
        int mk=0;
        for(int a=0;a<h;++a)if(cnt[a])mk|=1<<a;
        auto& row=f[s];row.fill(14);
        if((mk&(mk-1))==0){int a=bit(mk);row[a]=min(14,cnt[a]);continue;}
        for(int aa=mk;aa;aa&=aa-1){
            int a=bit(aa);
            const auto &child=f[s-stride[a]];
            for(int bb=mk&~((1<<a)-1);bb;bb&=bb-1){
                int b=bit(bb);
                if(a==b && cnt[a]<2)continue;
                int x=f[s-stride[b]][a],y=child[b],z=red(a,b);
                if(max(x,y)+z>13)continue;
                row[a]=min<int>(row[a],max(x,y+1*z)*z + x*(1-z));
                row[b]=min<int>(row[b],z?max(y,x+1):y);
            }
        }
    }
}
int leftI[33],rightI[33];
int L[32][32],R[32][32],uL[32][32],uR[32][32];
long long cuts[4];
bool check(int p,int q,int mid){
    // Assigned positions: [0,p) and [q,32). Check their internal ranks,
    // boundary deficits, and red-edge excesses (all persistent).
    int dL=0,dR=0,ex=0,exL=0;
    for(int side=0;side<2;++side){
        int lo=side?q:0,hi=side?32:p;
        for(int j=lo;j<hi;++j){
            R[j][j]=L[j][j]=1;
            for(int i=j-1;i>=lo;--i){
                int x=R[i][j-1],y=L[i+1][j];
                if(red(w[i],w[j])){
                    ex+=max(0,abs(x-y)-1);
                    R[i][j]=max(x,y+1);L[i][j]=max(y,x+1);
                    if(max(x,y)>=13)return false;
                }else{R[i][j]=x;L[i][j]=y;}
            }
        }
        if(!side){
            for(int j=0;j<p;++j)dL+=min(j+1,13)-L[0][j];
            exL=ex;
        }else for(int i=q;i<32;++i)dR+=min(32-i,13)-R[i][31];
    }
    // Up to reversal the first 16 positions have cost <= budget/2.
    if(dL+exL>budget/2 || dL+dR+ex>budget){++cuts[0];return false;}
    int s=mid;
    for(int i=p-1;i>=0;--i){
        s+=stride[w[i]];leftI[i]=s;
        int r=f[s][w[i]];
        if(r>13){++cuts[1];return false;}
        if(q)R[i][q-1]=r;
    }
    s=mid;
    for(int j=q;j<32;++j){
        s+=stride[w[j]];rightI[j]=s-mid;
        int l=f[s][w[j]];
        if(l>13){++cuts[1];return false;}
        if(p<32)L[p][j]=l;
    }
    if(!p||q==32)return true;
    for(int i=p-1;i>=0;--i)
        for(int j=q;j<32;++j){
            int a=w[i],b=w[j],set=leftI[i]+rightI[j];
            int x=max(R[i][j-1],(int)f[set-stride[b]][a]);
            int y=max(L[i+1][j],(int)f[set-stride[a]][b]);
            int z=red(a,b);
            if(max(x,y)+z>13){++cuts[2];return false;}
            R[i][j]=z?max(x,y+1):x;L[i][j]=z?max(y,x+1):y;
        }
    // Propagate upper rank bounds inwards. Across a red edge whose
    // children have rank intervals [lx,ux],[ly,uy], excess is at least
    // max(0,lx-uy-1,ly-ux-1); distinct cross edges charge separately.
    for(int i=0;i<p;++i)for(int j=31;j>=q;--j){
        int ur=13,ul=13;
        if(j<31)ur=min(uR[i][j+1],red(w[i],w[j+1])?uL[i][j+1]-1:13);
        if(i>0)ul=min(uL[i-1][j],red(w[i-1],w[j])?uR[i-1][j]-1:13);
        uR[i][j]=ur;uL[i][j]=ul;
        if(R[i][j]>ur || L[i][j]>ul){++cuts[3];return false;}
        if(i==0)dL+=min(j+1,13)-ul;
        if(j==31)dR+=min(32-i,13)-ur;
        if(red(w[i],w[j])){
            int ux=min(ur,ul-1),uy=min(ul,ur-1);
            ex+=max({0,R[i][j-1]-uy-1,L[i+1][j]-ux-1});
        }
    }
    if(dL+dR+ex>budget){++cuts[3];return false;}
    return true;
}
void dfs(int p,int q,int mid){
    deep=max(deep,32-q+p);
    if(!mid){
        // Independently evaluate all intervals; do not rely on relaxed DP.
        for(int j=0;j<32;++j){L[j][j]=R[j][j]=1;
            for(int i=j-1;i>=0;--i){
                int x=R[i][j-1],y=L[i+1][j];bool z=red(w[i],w[j]);
                if(max(x,y)+z>13)return;
                R[i][j]=z?max(x,y+1):x;L[i][j]=z?max(y,x+1):y;
            }
        }
        printf("WORD %d",id);for(int i=0;i<32;++i)printf(" %d",w[i]);puts("");hit=true;return;
    }
    bool left=p<=32-q;
    for(int a=0;a<h;++a)if(remn[a]){
        if(++tries>limit){cutoff=true;return;}
        int np=p+left,nq=q-!left;
        w[left?p:nq]=a;--remn[a];
        // At an empty middle avoid overlapping DP boundary buffers.
        if(np==nq || check(np,nq,mid-stride[a]))dfs(np,nq,mid-stride[a]);
        ++remn[a];
        if(hit||cutoff)return;
    }
}
int main(){
    if(scanf("%d%d%lld",&id,&h,&limit)!=3)return 1;
    full=1;
    for(int i=0;i<h;++i){if(scanf("%d",tot+i)!=1)return 1;
        stride[i]=full;full*=tot[i]+1;remn[i]=tot[i];}
    --full;int e2=0;
    for(int i=0;i<h;++i){
        if(scanf("%d",redm+i)!=1)return 1;
        for(int j=0;j<h;++j)if(!red(i,j))e2+=tot[i]*tot[j];
    }
    budget=e2-380;dp();
    printf("graph %d e=%d states=%d endpoint lower bounds:",id,e2/2,full+1);
    for(int i=0;i<h;++i)printf(" %d",f[full][i]);
    puts("");
    if(*min_element(f[full].begin(),f[full].begin()+h)<=13)dfs(0,32,full);
    printf("%s tries=%lld deepest=%d cuts=%lld,%lld,%lld,%lld\n",
        hit?"WITNESS":cutoff?"CUTOFF":"EXHAUSTED",tries,deep,cuts[0],cuts[1],cuts[2],cuts[3]);
}
'''
with TemporaryDirectory() as td:
    exe=Path(td)/"test"
    subprocess.run([shutil.which("g++") or "clang++","-x","c++","-","-std=c++17","-O3","-o",str(exe)],
                   input=src,text=True,check=True)
    t0=time.monotonic()
    for i,(g6,wt) in enumerate(models,1):
        G=nx.from_graph6_bytes(g6.encode());h=len(wt)
        red=[sum(1<<j for j in range(h) if not G.has_edge(k,j)) for k in range(h)]
        elapsed=time.monotonic()-t0
        if elapsed>245:break
        cap=8000000 if i<=4 else 1000000
        data=" ".join(map(str,[i,h,cap,*wt,*red]))
        run=subprocess.run([str(exe)],input=data,text=True,capture_output=True,check=True)
        print(run.stdout,end="",flush=True)
        words=[line for line in run.stdout.splitlines() if line.startswith("WORD ")]
        if words:
            w=list(map(int,words[0].split()[2:]))
            assert [w.count(k) for k in range(h)]==wt
            blue=lambda i,j:G.has_edge(w[i],w[j])
            L=[[1]*32 for _ in w];R=[[1]*32 for _ in w]
            for d in range(1,32):
                for a in range(32-d):
                    b=a+d;x,y=R[a][b-1],L[a+1][b]
                    L[a][b],R[a][b]=(y,x) if blue(a,b) else (max(y,x+1),max(x,y+1))
            ranks=max(map(max,L)),max(map(max,R))
            tri=sum(blue(a,b) and blue(b,c) and blue(a,c) for a,b,c in combinations(range(32),3))
            mask=sum(int(blue(a,b))<<k for k,(a,b) in enumerate(combinations(range(32),2)))
            print("blue mask",hex(mask),"ranks",ranks,"blue triangles",tri)
            assert max(ranks)<=13 and tri==0
            break
```
