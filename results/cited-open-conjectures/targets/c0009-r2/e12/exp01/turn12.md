```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil
import subprocess
import networkx as nx

# Seven-vertex remainder, e=195. Every size-13 red clique has an ordered
# word of length 13. Instead of committing to a seed word, assign the two
# ends of the full order. Project the unknown middle onto each maximal red
# clique. Its positions have domains of possible types, and all its internal
# edges are red regardless of the ordering. Propagate forbidden red edges
# through the entire projection, including the fixed exterior on BOTH sides.
rows=[
 ("GhI[aS",(5,5,5,5,2,2,6,2)),("GhI[aS",(5,5,5,5,2,3,5,2)),
 ("GhI[aS",(5,5,5,4,3,6,2,2)),("GhI[aS",(5,5,5,2,5,6,2,2)),
 ("GhI[aS",(5,5,5,3,4,6,2,2)),("GhI[aS",(5,5,5,5,2,4,4,2)),
 ("GiKc[g",(5,5,2,5,5,2,6,2)),("GiKc[g",(5,5,4,3,5,2,6,2)),
 ("GiKc[g",(5,5,3,4,5,2,6,2))]

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
int wt[8],leftn[8],rm[8],w[32],budget,secs,deep;
long long calls,projcut,costcut,probes;
bool timed,hit;
Clock::time_point startt;
vector<int> cliques;
int pc(int m){return __builtin_popcount((unsigned)m);}
int bit(int m){return __builtin_ctz((unsigned)m);}
bool red(int x,int y){return rm[x]>>y&1;}

// A Hall test on the at-most-three types of a Wagner independent set.
// For each subset U the positions restricted to U cannot outnumber its
// available copies. Equality also rules U out at all other positions.
bool hall(int *mid,int k,int mask,bool &changed){
    for(int u=(mask-1)&mask;u;u=(u-1)&mask){
        int cap=0,used=0;
        for(int b=u;b;b&=b-1)cap+=leftn[bit(b)];
        for(int j=0;j<k;++j)used+=!(mid[j]&~u);
        if(used>cap)return false;
        if(used==cap)for(int j=0;j<k;++j)if((mid[j]&~u) && (mid[j]&u)){
            mid[j]&=~u;changed=true;
        }
    }
    return true;
}
bool projection(int p,int q,int mask){
    int k=0,active=0;
    for(int b=mask;b;b&=b-1){
        int t=bit(b);k+=leftn[t];if(leftn[t])active|=1<<t;
    }
    int n=p+k+32-q;
    if(n<14)return true;
    int dom[32],single[32];
    for(int j=0;j<n;++j){
        if(j<p)single[j]=w[j];
        else if(j>=p+k)single[j]=w[q+j-p-k];
        else single[j]=-1;
        dom[j]=single[j]<0?active:1<<single[j];
    }
    unsigned char E[32][32],L[32][32],R[32][32],ol[32][33],orr[33][32];
    for(;;){
        ++probes;
        for(int j=0;j<n;++j){
            R[j][j]=L[j][j]=1;
            for(int i=j-1;i>=0;--i){
                bool e=single[i]<0?(single[j]<0 || !(dom[i]&~rm[single[j]])):
                                   !(dom[j]&~rm[single[i]]);
                E[i][j]=e;
                int x=R[i][j-1],y=L[i+1][j];
                if(e && max(x,y)>=13)return false;
                R[i][j]=e?max(x,y+1):x;L[i][j]=e?max(y,x+1):y;
            }
        }
        // orr[g][r] is the maximum number of predecessors attachable
        // to r, first taking a vertex <g and then one >r. ol is its mirror.
        for(int i=0;i<n;++i){
            ol[i][n]=0;
            for(int j=n-1;j>=i;--j){
                int z=i?orr[i-1][j]:0;
                if(i && E[i-1][j])z=max(z,1+ol[i-1][j+1]);
                orr[i][j]=z;
                if(j>i)ol[i][j]=max<int>(ol[i][j+1],E[i][j]?1+z:0);
            }
        }
        bool changed=false;
        for(int j=p;j<p+k;++j){
            int d=dom[j];
            for(int i=0;i<p;++i)if(!E[i][j] && (d&rm[single[i]])){
                if(orr[i][j]+R[i][j-1]>=13 || ol[i][j+1]+L[i+1][j]>=13)
                    d&=~rm[single[i]];
            }
            for(int r=p+k;r<n;++r)if(!E[j][r] && (d&rm[single[r]])){
                if(orr[j][r]+R[j][r-1]>=13 || ol[j][r+1]+L[j+1][r]>=13)
                    d&=~rm[single[r]];
            }
            if(!d)return false;
            if(d!=dom[j]){dom[j]=d;changed=true;}
        }
        if(!hall(dom+p,k,active,changed))return false;
        if(!changed)return true;
    }
}
int blockcost(int lo,int hi,bool reverse){
    int rr[32],cost=0,n=hi-lo;
    for(int j=0;j<n;++j){
        int t=w[reverse?hi-1-j:lo+j],l=1;rr[j]=1;
        for(int i=j-1;i>=0;--i)if(red(w[reverse?hi-1-i:lo+i],t)){
            int x=rr[i],y=l;
            if(max(x,y)>=13)return 1000;
            cost+=max(0,abs(x-y)-1);
            rr[i]=max(x,1+y);l=max(y,1+x);
        }
        cost+=min(j+1,13)-l;
    }
    return cost;
}
bool check(int p,int q){
    int a=blockcost(0,p,false);
    if(a>budget/2 || a+blockcost(q,32,true)>budget){++costcut;return false;}
    for(int m:cliques)if(!projection(p,q,m)){++projcut;return false;}
    return true;
}
void dfs(int p,int q){
    if(hit||timed)return;
    ++calls;deep=max(deep,32-q+p);
    if((calls&511)==0 && chrono::duration<double>(Clock::now()-startt).count()>secs){
        timed=true;return;
    }
    if(p==q){
        if(blockcost(0,32,false)>=1000)return;
        printf("WORD");for(int a:w)printf(" %d",a);puts("");hit=true;return;
    }
    bool left=p<=32-q;
    int pos=left?p:q-1;
    for(int a=0;a<8;++a)if(leftn[a]){
        w[pos]=a;--leftn[a];
        if(check(p+left,q-!left))dfs(p+left,q-!left);
        ++leftn[a];if(hit||timed)return;
    }
}
int main(){
    if(scanf("%d",&secs)!=1)return 1;
    for(int &a:wt)if(scanf("%d",&a)!=1)return 1;
    for(int &a:rm)if(scanf("%d",&a)!=1)return 1;
    copy(wt,wt+8,leftn);
    int degsum=0;for(int i=0;i<8;++i)for(int j=0;j<8;++j)
        if(!red(i,j))degsum+=wt[i]*wt[j];
    budget=degsum-380;
    vector<pair<int,int>> v;
    for(int m=1;m<256;++m){
        int common=255,size=0;
        for(int s=m;s;s&=s-1){int i=bit(s);common&=rm[i];size+=wt[i];}
        if(m==common)v.push_back({-size,m});
    }
    sort(v.begin(),v.end());for(auto [sz,m]:v)cliques.push_back(m);
    startt=Clock::now();dfs(0,32);
    printf("%s nodes=%lld depth=%d projectionCuts=%lld boundaryCuts=%lld projectionPasses=%lld\n",
           hit?"WITNESS":timed?"PARTIAL":"EXHAUSTED",calls,deep,projcut,costcut,probes);
}
'''

def verify(G,wt,w):
    assert len(w)==32 and tuple(w.count(i) for i in G)==wt
    blue=lambda i,j:G.has_edge(w[i],w[j])
    L=[[1]*32 for _ in w]; R=[[1]*32 for _ in w]
    for j in range(32):
        for i in range(j-1,-1,-1):
            x,y=R[i][j-1],L[i+1][j]
            L[i][j],R[i][j]=(y,x) if blue(i,j) else (max(y,x+1),max(x,y+1))
    ranks=max(map(max,L)),max(map(max,R))
    tri=sum(blue(i,j) and blue(i,k) and blue(j,k) for i,j,k in combinations(range(32),3))
    mask=sum(int(blue(i,j))<<b for b,(i,j) in enumerate(combinations(range(32),2)))
    assert mask.bit_count()==195 and max(ranks)<=13 and tri==0
    print("COUNTEREXAMPLE ordered blue mask",hex(mask),"red ranks",ranks,"blue triangles",tri)

with TemporaryDirectory() as td:
    exe=Path(td)/"project"
    subprocess.run([shutil.which("g++") or "clang++","-x","c++","-","-std=c++17",
                    "-O3","-o",str(exe)],input=src,text=True,check=True)
    t0=monotonic()
    exhausted=[1]; pending=[]
    for no in [7,4,3,8,2,5,6,9]:
        g6,wt=rows[no-1]
        G=nx.from_graph6_bytes(g6.encode())
        assert len(wt)==len(G)==8 and sum(wt)==32 and sum(wt[i]*wt[j] for i,j in G.edges)==195
        rm=[sum(1<<j for j in G if not G.has_edge(i,j)) for i in G]
        remaining=251-(monotonic()-t0)
        if remaining<2:break
        sec=max(1,int(remaining/(10-len(exhausted)-len(pending)-1)))
        out=subprocess.check_output([str(exe)],text=True,input=" ".join(map(str,[sec,*wt,*rm])))
        print("195-edge graph",no,out.strip(),flush=True)
        words=[l for l in out.splitlines() if l.startswith("WORD ")]
        if words:
            verify(G,wt,list(map(int,words[0].split()[1:])));break
        (exhausted if out.startswith("EXHAUSTED") else pending).append(no)
    print("e=195 exhausted",sorted(exhausted),"partial",sorted(pending),
          "unstarted",sorted(set(range(1,10))-set(exhausted+pending)),flush=True)
```
