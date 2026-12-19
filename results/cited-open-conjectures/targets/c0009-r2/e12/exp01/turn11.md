```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil
import subprocess
import networkx as nx

# Seven-vertex remainder, exactly 195 blue edges: the nine reconstructions
# from turn 9. Search their orders, keeping the anchor graph fixed. In addition
# to single-vertex gap pruning, use a necessary condition on WHOLE remaining
# red cliques: if all their legal gaps lie in [l,r], every completion contains
# the prefix through gap l, then the whole clique, then the suffix from gap r.
# In this projection keep only edges to the clique red for every member.
rows = [
    ("GhI[aS", (5,5,5,5,2,2,6,2)),
    ("GhI[aS", (5,5,5,5,2,3,5,2)),
    ("GhI[aS", (5,5,5,4,3,6,2,2)),
    ("GhI[aS", (5,5,5,2,5,6,2,2)),
    ("GhI[aS", (5,5,5,3,4,6,2,2)),
    ("GhI[aS", (5,5,5,5,2,4,4,2)),
    ("GiKc[g", (5,5,2,5,5,2,6,2)),
    ("GiKc[g", (5,5,4,3,5,2,6,2)),
    ("GiKc[g", (5,5,3,4,5,2,6,2)),
]

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using W=array<unsigned char,32>;
using U=uint32_t;
using Clock=chrono::steady_clock;
int wt[8], rm[9], leftn[8], seed, nseconds;
long long ch[33][33], nodes, seeds, emptydom, blockcut, seedtotal;
vector<pair<int,int>> cliques;
bool hit, timeout_;
Clock::time_point start_;
int deepest;
int ct(U u){return __builtin_popcount(u);}
int bit(U u){return __builtin_ctz(u);}
int last(U u){return 31-__builtin_clz(u);}
bool red(int x,int y){return rm[x]>>y&1;}

bool avoid(const W& w,int n){
    int R[32];
    for(int j=0;j<n;++j){
        R[j]=1; int L=1;
        for(int i=j-1;i>=0;--i)if(red(w[i],w[j])){
            int x=R[i],y=L;
            if(x>=13||y>=13)return false;
            R[i]=max(x,1+y); L=max(y,1+x);
        }
    }
    return true;
}
W ins(W w,int n,int t,int g,int k){
    move_backward(w.begin()+g,w.begin()+n,w.begin()+n+k);
    fill_n(w.begin()+g,k,t);return w;
}
void gaps(const W& w,int n,U* dom){
    unsigned char L[32][32],R[32][32],ol[32][33],orr[33][32];
    for(int j=0;j<n;++j){
        R[j][j]=L[j][j]=1;
        for(int i=j-1;i>=0;--i){
            int x=R[i][j-1],y=L[i+1][j];
            if(red(w[i],w[j])){
                R[i][j]=max(x,y+1);L[i][j]=max(y,x+1);
            }else{R[i][j]=x;L[i][j]=y;}
        }
    }
    for(int i=0;i<n;++i){
        ol[i][n]=0;
        for(int j=n-1;j>=i;--j){
            int o=i?orr[i-1][j]:0;
            if(i && red(w[i-1],w[j]))o=max(o,1+ol[i-1][j+1]);
            orr[i][j]=o;
            if(j>i)ol[i][j]=max<int>(ol[i][j+1],red(w[i],w[j])?1+o:0);
        }
    }
    U active=0;for(int t=0;t<8;++t)if(leftn[t])active|=1u<<t;
    fill_n(dom,8,0);
    for(int g=0;g<=n;++g){
        U bad=0;
        for(int side=0;side<2;++side){
            U at[14]={255};
            for(int j=side?g-1:g;side?j>=0:j<n;side?--j:++j){
                int m=rm[w[j]]&255,o=side?ol[j][g]:orr[g][j];
                bad|=m&at[max(0,12-o)];
                int in=side?R[j][g-1]:L[g][j];
                if(in>=13)bad|=m;
                for(int k=1;k<=in;++k)at[k]|=m;
            }
        }
        for(U x=active&~bad;x;x&=x-1)dom[bit(x)]|=U(1)<<g;
    }
}
// Test the forced block projection. An artificial letter 8 has only the
// red adjacencies common to all the letters that it represents.
bool projected(const W& w,int n,int lo,int hi,int count,int common){
    if(n-hi+lo+count<14)return true;
    W v;
    copy_n(w.begin(),lo,v.begin());fill_n(v.begin()+lo,count,8);
    copy(w.begin()+hi,w.begin()+n,v.begin()+lo+count);
    rm[8]=common|256;
    for(int i=0;i<8;++i)rm[i]=(rm[i]&255)|(((common>>i)&1)<<8);
    return avoid(v,n-hi+lo+count);
}
bool block_ok(const W& w,int n,const U* d,int active){
    // For each active red clique, also test subgroups concentrated in a
    // narrower gap interval; singletons are included in cliques[].
    for(auto [q,common]:cliques){
        if((active&q)!=q)continue;
        U u=0;int k=0;
        for(U b=q;b;b&=b-1){int t=bit(b);u|=d[t];k+=leftn[t];}
        if(k<2)continue;
        int lo=bit(u),hi=last(u);
        if(k<=hi-lo && n<18)continue; // only skips an optional test
        if(!projected(w,n,lo,hi,k,common))return false;
    }
    return true;
}
void dfs(const W& w,int n,int fixed=-1,int lo=0){
    ++nodes;deepest=max(deepest,n);
    if((nodes&4095)==0 && chrono::duration<double>(Clock::now()-start_).count()>nseconds){
        timeout_=true;return;
    }
    if(n==32){
        if(!avoid(w,32))abort();
        printf("WORD");for(auto x:w)printf(" %d",int(x));puts("");hit=true;return;
    }
    U d[8];gaps(w,n,d);
    int t=-1,active=0;long long best=1LL<<60;
    for(int a=0;a<8;++a)if(leftn[a]){
        active|=1<<a;
        if(a==fixed)d[a]&=~U(0)<<lo;
        int q=ct(d[a]);if(!q){++emptydom;return;}
        long long cost=ch[q+leftn[a]-1][leftn[a]];
        if(cost<best || (cost==best && leftn[a]>leftn[t])){best=cost;t=a;}
    }
    if(fixed>=0)t=fixed;
    if(n>=15 && ct(d[t])>1 && !block_ok(w,n,d,active)){++blockcut;return;}
    if(ct(d[t])==1){
        int k=leftn[t];auto v=ins(w,n,t,bit(d[t]),k);
        if(k>1 && !avoid(v,n+k)){++blockcut;return;}
        leftn[t]=0;dfs(v,n+k);leftn[t]=k;return;
    }
    --leftn[t];
    for(U u=d[t];u;u&=u-1){
        int g=bit(u);
        dfs(ins(w,n,t,g,1),n+1,leftn[t]?t:-1,g+1);
        if(hit||timeout_)break;
    }
    ++leftn[t];
}
int main(){
    if(scanf("%d",&nseconds)!=1)return 1;
    for(int& x:wt)if(scanf("%d",&x)!=1)return 1;
    for(int i=0;i<8;++i)if(scanf("%d",rm+i)!=1)return 1;
    for(int i=0;i<=32;++i){ch[i][0]=ch[i][i]=1;
        for(int j=1;j<i;++j)ch[i][j]=ch[i-1][j]+ch[i-1][j-1];}
    seedtotal=1LL<<60;
    for(int m=1;m<256;++m){
        int c=255,n=0;long long v=1;
        for(U b=m;b;b&=b-1)c&=rm[bit(b)];
        if((m&c)!=m)continue;
        for(U b=m;b;b&=b-1){int k=wt[bit(b)];n+=k;v*=ch[n][k];}
        cliques.push_back({m,c});
        if(n==13 && v<seedtotal){seedtotal=v;seed=m;}
    }
    if(!seed)return 2;
    W w{};int n=0;
    for(int t=0;t<8;++t){
        if(seed>>t&1){fill_n(w.begin()+n,wt[t],t);n+=wt[t];}
        else leftn[t]=wt[t];
    }
    start_=Clock::now();
    do{
        if(lexicographical_compare(w.rend()-13,w.rend(),w.begin(),w.begin()+13))continue;
        dfs(w,13);if(timeout_||hit)break;++seeds;
    }while(next_permutation(w.begin(),w.begin()+13));
    printf("%s seedMask=%d seedOrders=%lld finishedUpToReversal=%lld nodes=%lld empty=%lld blockCuts=%lld deepest=%d\n",
           hit?"WITNESS":timeout_?"PARTIAL":"EXHAUSTED",seed,seedtotal,seeds,nodes,emptydom,blockcut,deepest);
}
'''
def certificate(G, wt, w):
    assert len(w)==32 and tuple(w.count(i) for i in G)==wt
    blue=lambda i,j:G.has_edge(w[i],w[j])
    mask=sum(int(blue(i,j))<<b for b,(i,j) in enumerate(combinations(range(32),2)))
    L=[[1]*32 for _ in w]; R=[[1]*32 for _ in w]
    for j in range(32):
        for i in range(j-1,-1,-1):
            x,y=R[i][j-1],L[i+1][j]
            L[i][j],R[i][j]=(y,x) if blue(i,j) else (max(y,x+1),max(x,y+1))
    ranks=(max(map(max,L)),max(map(max,R)))
    triangles=sum(blue(i,j) and blue(i,k) and blue(j,k)
                  for i,j,k in combinations(range(32),3))
    assert mask.bit_count()==195 and max(ranks)<=13 and triangles==0
    print("COUNTEREXAMPLE ordered blue mask",hex(mask),"ranks",ranks,
          "blue triangles",triangles,flush=True)

with TemporaryDirectory() as td:
    exe=Path(td)/"orders"
    subprocess.run([shutil.which("g++") or "clang++","-x","c++","-","-std=c++17",
                    "-O3","-o",str(exe)],input=src,text=True,check=True)
    data=[]
    for no,(g6,wt) in enumerate(rows,1):
        G=nx.from_graph6_bytes(g6.encode())
        assert len(wt)==len(G)==8 and sum(wt)==32
        assert sum(wt[i]*wt[j] for i,j in G.edges)==195
        assert sum(nx.triangles(G).values())==0
        if no==1:continue # Already exhausted on turn 6.
        rm=[sum(1<<j for j in G if not G.has_edge(i,j)) for i in G]
        from math import factorial,prod
        seedcost=min(factorial(13)//prod(factorial(wt[t]) for t in s)
                     for r in range(1,9) for s in combinations(range(8),r)
                     if sum(wt[t] for t in s)==13 and all(not G.has_edge(x,y)
                                                         for x,y in combinations(s,2)))
        data.append((seedcost,no,G,wt,rm))
    data.sort(key=lambda t:(t[0],t[1]))
    print("195-edge search schedule (raw clique orders, graph id):",
          [(cost,no) for cost,no,*_ in data],flush=True)
    t0=monotonic(); exhausted=[1]; partial=[]; tested=0
    for cost,no,G,wt,rm in data:
        remaining=251-(monotonic()-t0)
        if remaining<3:break
        seconds=max(2,min(65,int(remaining/(len(data)-tested))))
        out=subprocess.check_output([str(exe)],text=True,
                                    input=" ".join(map(str,[seconds,*wt,*rm])))
        tested+=1
        print("195-edge graph",no,out.strip(),flush=True)
        words=[l for l in out.splitlines() if l.startswith("WORD ")]
        if words:
            certificate(G,wt,list(map(int,words[0].split()[1:])));break
        (exhausted if out.startswith("EXHAUSTED") else partial).append(no)
    print("seven-remainder e=195 order exhaustion:",sorted(exhausted),
          "partial:",sorted(partial),"unstarted:",[d[1] for d in data[tested:]],flush=True)
```
