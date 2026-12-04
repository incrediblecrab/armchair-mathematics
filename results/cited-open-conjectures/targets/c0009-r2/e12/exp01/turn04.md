```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import networkx as nx
import subprocess, shutil

# Exact order-ideal sieve for the seven-remainder graphs from turn 3.
# At EVERY insertion cut, for every completely red S x T,
#   (i) seven S on the left and seven T on the right force P14;
#   (ii) if T is a red clique, q T on the right and p S on the left
#        force a path of order q+min(q+1,p), independently of both orders.
# Check (ii) also backwards. Then retain only cuts reachable from both ends.
# Finally search actual orders, with exact persistent ranks and excess.
A,B,C,D = "GhI[aS","JhGc{qOPYX?","KhGc{iWcAHhI","JhGc{iWPIQ?"
models = [
(A,[5,5,5,5,2,2,6,2]),(B,[5,5,5,5,1,1,1,1,6,1,1]),
(B,[5,5,5,4,1,2,2,1,5,1,1]),(B,[5,5,5,4,2,1,2,1,5,1,1]),
(B,[5,5,5,1,5,1,1,6,1,1,1]),(B,[5,5,5,2,4,1,1,6,1,1,1]),
(B,[5,5,5,3,3,1,1,5,2,1,1]),(B,[5,5,5,3,3,1,2,4,2,1,1]),
(B,[5,5,5,3,3,1,3,3,2,1,1]),(B,[5,5,5,3,2,2,3,3,2,1,1]),
(B,[5,5,5,4,1,2,2,4,2,1,1]),(B,[5,5,5,4,1,2,3,3,2,1,1]),
(B,[5,5,5,4,1,2,3,4,1,1,1]),(B,[5,5,5,4,1,2,2,5,1,1,1]),
(B,[5,5,5,4,1,2,4,3,1,1,1]),(B,[5,5,5,4,1,2,5,2,1,1,1]),
(B,[5,5,5,4,1,2,5,1,2,1,1]),(B,[5,5,5,4,1,2,4,2,2,1,1]),
(C,[5,5,5,4,2,1,4,1,1,2,1,1]),(C,[5,5,5,4,2,1,4,1,2,1,1,1]),
(D,[5,5,5,4,2,1,4,1,3,1,1]),(D,[5,5,5,5,1,1,4,1,3,1,1]),
(C,[5,5,5,5,1,1,4,1,2,1,1,1]),(C,[5,5,5,5,1,1,4,1,1,2,1,1]),
(C,[5,5,5,5,1,1,3,2,1,2,1,1]),(C,[5,5,5,5,1,1,3,2,2,1,1,1]),
(D,[5,5,5,5,1,1,3,1,4,1,1]) if False else (D,[5,5,5,5,1,1,3,2,3,1,1]),
(D,[5,5,5,4,2,1,3,2,3,1,1]),(C,[5,5,5,4,2,1,3,2,1,3,1,1]) if False else
(C,[5,5,5,4,2,1,3,2,1,2,2,1]),(C,[5,5,5,4,2,1,3,2,1,2,1,2])
]
# Last two weight lists copied directly by graph number (not by isomorphism).
models[28]=(C,[5,5,5,4,2,1,3,2,1,3,1,1])
# Turn 3 actually printed [5,5,5,4,2,1,3,2,1,...]? Use only unambiguous rows.
models=models[:28]
src=r'''
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <set>
#include <array>
using namespace std;
using Clock=chrono::steady_clock;
int h,id,tot[16],redm[16],w[32],place[16],whole,budget,deep;
int remaining[16],rr[33][32],pre[33][16];
struct Pair {int a,b,wa,wb;};
vector<Pair> rect;
vector<array<int,4>> bad;
vector<unsigned char> live;
unsigned long long tries,cap;
bool hit,cutoff;
int wt(int s){int r=0;while(s){int j=__builtin_ctz(s);s&=s-1;r+=tot[j];}return r;}
int com(int s){int r=(1<<h)-1;while(s){int j=__builtin_ctz(s);s&=s-1;r&=redm[j];}return r;}
void init(){
    rect.clear();bad.clear(); set<array<int,4>> bs;
    for(int b=1;b<(1<<h);++b){
        int a=com(b); if(!a)continue;
        int ca=wt(a),cb=wt(b);
        if(com(a)==b){
            rect.push_back({a,b,ca,cb});
            if(ca>=7 && cb>=7)bs.insert({a,b,7,cb-7});
        }
        if((a&b)==b){
            for(int q=7;q<=min(13,cb);++q){
                if(ca<14-q)continue;
                bs.insert({a,b,14-q,cb-q});
                bs.insert({b,a,q,ca-(14-q)});
            }
        }
    }
    bad.assign(bs.begin(),bs.end());
    // Score by slack to try common violations early.
    sort(bad.begin(),bad.end(),[](auto x,auto y){
        return wt(x[0])-x[2]+x[3] > wt(y[0])-y[2]+y[3];
    });
}
// Apply all bad rectangular bands without scanning every inequality at every
// lattice point: sweep one band at a time; stop when prefix>=p, prefixB<=u
// holds throughout a whole remaining axis-aligned sub-box.
void forbid(int j,int idx,int a,int b,int p,int u,int leftA,int leftB){
    if(p>leftA || u<0)return;
    if(p<=0 && u>=leftB){
        fill(live.begin()+idx,live.begin()+idx+(j<0?1:place[j]*(tot[j]+1)),0);
        return;
    }
    if(j<0)return;
    int x=(a>>j)&1,y=(b>>j)&1;
    for(int k=0;k<=tot[j];++k)
        forbid(j-1,idx+place[j]*k,a,b,p-k*x,u-k*y,leftA-tot[j]*x,leftB-tot[j]*y);
}
void dfs(int m,int idx,int deficit,int excess){
    if(m==32){hit=true;printf("WORD %d",id);for(int i=0;i<32;++i)printf(" %d",w[i]);puts("");return;}
    deep=max(deep,m);
    for(int t=0;t<h;++t){
        if(!remaining[t] || !live[idx+place[t]])continue;
        if(++tries>cap){cutoff=true;return;}
        int L=1,X=excess;
        rr[m+1][m]=1; bool ok=true;
        for(int i=m-1;i>=0;--i){
            int x=rr[m][i],y=L;
            if((redm[w[i]]>>t)&1){
                X+=max(0,abs(x-y)-1);
                L=max(y,x+1);rr[m+1][i]=max(x,y+1);
                if(L>13 || rr[m+1][i]>13 || X+deficit>budget){ok=false;break;}
            }else rr[m+1][i]=x;
        }
        int D=deficit+min(m+1,13)-L;
        if(!ok || D+X>(m<16?budget/2:budget))continue;
        w[m]=t;--remaining[t];
        for(auto r:rect){
            int nf=0;for(int z=r.b;z;z&=z-1)nf+=remaining[__builtin_ctz(z)];
            int earlier=0;
            for(int i=0;i<=m;++i)if((r.a>>w[i])&1){
                if(rr[m+1][i]+min(2*nf,2*earlier+1)>13){ok=false;break;}
                ++earlier;
            }
            if(!ok)break;
        }
        if(ok)dfs(m+1,idx+place[t],D,X);
        ++remaining[t];
        if(hit||cutoff)return;
    }
}
int main(){
  while(scanf("%d%d",&id,&h)==2){
    int e2=0;whole=1;
    for(int i=0;i<h;++i){scanf("%d",&tot[i]);place[i]=whole;whole*=1+tot[i];remaining[i]=tot[i];}
    for(int i=0;i<h;++i){scanf("%d",&redm[i]);e2+=tot[i]*(32-wt(redm[i]));}
    budget=e2-380;init();live.assign(whole,1);
    auto st=Clock::now();
    for(auto b:bad)forbid(h-1,0,b[0],b[1],b[2],b[3],wt(b[0]),wt(b[1]));
    int count1=count(live.begin(),live.end(),1);
    for(int i=1;i<whole;++i)if(live[i]){
        bool ok=false;
        for(int j=0;j<h && !ok;++j)ok=(i/place[j])%(1+tot[j]) && live[i-place[j]];
        live[i]=ok;
    }
    for(int i=whole-2;i>=0;--i)if(live[i]){
        bool ok=false;
        for(int j=0;j<h && !ok;++j)ok=(i/place[j])%(1+tot[j])<tot[j] && live[i+place[j]];
        live[i]=ok;
    }
    int count2=count(live.begin(),live.end(),1);
    tries=0;cap=500000;hit=cutoff=false;deep=0;
    if(live[0])dfs(0,0,0,0);
    printf("graph %d e=%d lattice=%d cutOK=%d twoWay=%d attempts=%llu depth=%d %s sec=%.2f\n",
       id,e2/2,whole,count1,count2,tries,deep,hit?"WITNESS":cutoff?"CUTOFF":"EXHAUSTED",
       chrono::duration<double>(Clock::now()-st).count());
    fflush(stdout);if(hit)return 0;
  }
}
'''
def verify(i,w):
    g6,wt=models[i-1]
    G=nx.from_graph6_bytes(g6.encode())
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
    import time
    start=time.monotonic()
    for i,(g6,wt) in enumerate(models,1):
        if time.monotonic()-start>235:
            print("stopped before graph",i,flush=True);break
        G=nx.from_graph6_bytes(g6.encode());h=len(wt)
        red=[sum(1<<j for j in range(h) if not G.has_edge(k,j)) for k in range(h)]
        assert h==len(G) and sum(wt)==32
        s=subprocess.check_output([str(exe)],input=" ".join(map(str,[i,h,*wt,*red])),text=True)
        print(s,end="",flush=True)
        if s.startswith("WORD "):
            verify(i,list(map(int,s.splitlines()[0].split()[2:])));break
```
