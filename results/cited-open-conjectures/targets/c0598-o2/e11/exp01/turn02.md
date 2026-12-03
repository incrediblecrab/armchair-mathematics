```python
import ctypes as ct
import itertools
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx

work = Path(tempfile.mkdtemp(prefix="split14-", dir=".")).resolve()
print("Checkpoint directory:", work.name, flush=True)
src = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using U=uint32_t;
int pc(U x){return __builtin_popcount(x);}
int idx(U x){return __builtin_ctz(x);}
#define EACH(i,m) for(U left_##i=(m);left_##i;left_##i&=left_##i-1) if(int i=idx(left_##i);true)

bool path6(const U*A,int i,U avail,int len){
    U q=A[i]&avail;
    if(len==5)return q;
    EACH(j,q) if(path6(A,j,avail&~A[i],len+1))return true;
    return false;
}
extern "C" int p6(int n,const U*A){
    U all=(1u<<n)-1;
    for(int i=0;i<n;++i)if(path6(A,i,all^(1u<<i),1))return 1;
    return 0;
}
// Mark a mask invalid iff some five old vertices together with the
// new vertex induce P6. The old graph is assumed P6-free.
extern "C" void ext(int n,const U*A,unsigned char*ok){
    U all=(1u<<n)-1;
    std::fill(ok,ok+all+1,1);
    for(U s=31;s<=all;){
        U low=s&-s, next=s+low, following=next|(((next^s)>>2)/low);
        U rem=s,ends[2]={},part[2]={};int comps=0;
        bool good=true;
        while(rem&&good){
            if(comps==2){good=false;break;}
            U front=rem&-rem,cc=front,e=0;int sum=0;
            while(front){
                int i=idx(front);front&=front-1;
                U ns=A[i]&s;int d=pc(ns);
                if(d>2){good=false;break;}
                if(d<=1)e|=1u<<i;
                sum+=d;front|=ns&~cc;cc|=ns;
            }
            if(sum!=2*(pc(cc)-1))good=false;
            ends[comps]=e;part[comps++]=cc;rem&=~cc;
        }
        if(good){
            U free=all^s;
            auto exclude=[&](U p){
                for(U t=free;;t=(t-1)&free){ok[p|t]=0;if(!t)break;}
            };
            EACH(i,ends[0]){
                if(comps==1)exclude(1u<<i);
                else {EACH(j,ends[1])exclude((1u<<i)|(1u<<j));}
            }
        }
        s=following;
    }
}
// If all components outside some closed neighborhood dismantle to
// points, a guard there and one mobile cop suffice.
bool guardwin(int n,const U*A){
    U all=(1u<<n)-1;
    for(int u=0;u<n;++u){
        U s=all&~(A[u]|(1u<<u));
        while(true){
            bool changed=false,edge=false;
            EACH(i,s){
                U ns=A[i]&s;edge|=bool(ns);
                EACH(j,ns)if(!(ns&~(A[j]|(1u<<j)))){
                    s^=1u<<i;changed=true;break;
                }
                if(changed)break;
            }
            if(!edge)return true;
            if(!changed)break;
        }
    }
    return false;
}
// Fixed point for two ordered mobile cops; h low bits are the robber
// domain. Return states before a cop move, not before a robber reply.
extern "C" U game(int n,const U*A,int h,int x,int y){
    U all=(1u<<h)-1,N[26],W[26][26],P[26][26],Q[26][26];
    U lut[4][256]={};
    for(int i=0;i<n;++i)N[i]=A[i]|(1u<<i);
    for(int b=0;b<(h+7)/8;++b)
      for(int s=1;s<256;++s){
        int i=8*b+idx(s);
        lut[b][s]=lut[b][s&(s-1)]|(i<h?(N[i]&all):0);
      }
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)W[i][j]=all&~(N[i]|N[j]);
    while(W[x][y]){
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            U s=W[i][j];
            P[i][j]=lut[0][s&255]|lut[1][(s>>8)&255]|
                    lut[2][(s>>16)&255]|lut[3][s>>24];
        }
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            U t=all;
            EACH(a,N[i]){t&=P[a][j];if(!t)break;}
            Q[i][j]=t;
        }
        bool change=false;
        for(int i=0;i<n;++i)for(int j=i;j<n;++j){
            U t=W[i][j];
            EACH(b,N[j]){t&=Q[i][b];if(!t)break;}
            change|=t!=W[i][j];W[i][j]=W[j][i]=t;
        }
        if(!change)break;
    }
    return W[x][y];
}
extern "C" int grow(int n,const U*A,U*out){
    U all=(1u<<n)-1,B[26]; int cnt=0;
    std::vector<unsigned char> ok(all+1);
    ext(n,A,ok.data());
    for(U m=1;m<=all;++m)if(ok[m]&&pc(m)<=n-4){
        for(int i=0;i<n;++i)B[i]=A[i]|(((m>>i)&1)<<n);
        B[n]=m;
        if(!guardwin(n+1,B)&&game(n+1,B,n+1,0,0))out[cnt++]=m;
    }
    return cnt;
}
'''
(work/"lib.cc").write_text(src)
subprocess.run(["g++","-O3","-std=c++17","-shared","-fPIC",str(work/"lib.cc"),
                "-o",str(work/"lib.so")],check=True)
lib=ct.CDLL(str(work/"lib.so"))
U=ct.c_uint32
def adj(G):
    return [sum(1<<j for j in G[i]) for i in range(len(G))]
def arr(A):
    return (U*len(A))(*A)
def g6(G):
    return nx.to_graph6_bytes(G,header=False).strip().decode()
def foldfree(G):
    A=adj(G)
    return not any(i!=j and not (a & ~(b|1<<j))
                   for i,a in enumerate(A) for j,b in enumerate(A))
def invariant(G):
    A=adj(G)
    return tuple(sorted((a.bit_count(),sum((a&A[j]).bit_count() for j in G[i]),
                         tuple(sorted(A[j].bit_count() for j in G[i])))
                        for i,a in enumerate(A)))
P=nx.petersen_graph()
assert lib.p6(10,arr(adj(P)))==0
assert lib.game(10,arr(adj(P)),10,0,0)
assert lib.game(5,arr(adj(nx.cycle_graph(5))),5,0,0)==0
graphs=[P]
for n in range(10,14):
    start=time.monotonic()
    buckets=defaultdict(list)
    raw=0
    for G in graphs:
        A=adj(G)
        out=(U*(1<<n))()
        count=lib.grow(n,arr(A),out)
        raw+=count
        for m in out[:count]:
            F=G.copy()
            F.add_node(n)
            F.add_edges_from((n,i) for i in range(n) if m>>i&1)
            bucket=buckets[invariant(F)]
            if not any(nx.is_isomorphic(F,H) for H in bucket):
                bucket.append(F)
    graphs=list(itertools.chain.from_iterable(buckets.values()))
    print("order",n+1,"labelled extensions",raw,"distinct",len(graphs),
          "fold-free",sum(map(foldfree,graphs)),"seconds",round(time.monotonic()-start,2),flush=True)
    (work/f"chain{n+1}.g6").write_text("".join(g6(G)+"\n" for G in graphs))
ff=[g6(G) for G in graphs if foldfree(G)]
print("Order-14 fold-free representatives from resistant extension chains:",repr(ff))
print("This generation has not assumed that every core has such a chain.")
```
