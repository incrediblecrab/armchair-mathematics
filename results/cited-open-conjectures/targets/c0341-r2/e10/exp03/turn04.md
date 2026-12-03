```python
import base64, ctypes as C, itertools, os, random, subprocess, tempfile
from time import monotonic
from collections import Counter

start = monotonic()
end = start + 267
tmp = tempfile.TemporaryDirectory()
src = r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
using W=uint64_t;
using Clock=std::chrono::steady_clock;
constexpr int N=47,B=19;
constexpr W ALL=(1ULL<<N)-1, ALT=0x5555555555555555ULL;
inline W bit(int v){return 1ULL<<v;}
inline int pc(W z){return __builtin_popcountll(z);}
inline int lo(W z){return __builtin_ctzll(z);}
inline int cap(W z){
    return std::min(pc((z|(z>>1))&ALT),pc(((z<<1)|z)&ALT));
}
struct State {W h[N],p[2][N];};
static State base;
static W notcross[N][N][N],seed[N];
static std::vector<W> memory;
static Clock::time_point deadline;
static unsigned long long nodes,zeros,branches;
static int sepsteps;
static State answer;
static std::vector<int> chosen,answerl;
static inline void add(W* a,int u,int v){a[u]|=bit(v);a[v]|=bit(u);}
static inline void erase(W* a,int u,int v){a[u]&=~bit(v);a[v]&=~bit(u);}
static inline W expand(const W* a,W z){
    W r=0;while(z){r|=a[lo(z)];z&=z-1;}return r;
}
static void take(State& s,int p,int u,int v){
    add(s.h,u,v);
    erase(s.p[0],u,v);erase(s.p[1],u,v);
    for(int w=0;w<N;w++)s.p[p][w]&=notcross[u][v][w];
}
static void filter(State& s){
    W two[N];
    for(int i=0;i<N;i++)two[i]=expand(s.h,s.h[i]);
    for(int i=0;i<N;i++){
        W bad=expand(two,two[i]);
        s.p[0][i]&=~bad;s.p[1][i]&=~bad;
    }
}
// Exact independent-set decision by coloring the complement with cliques.
static W indep(const W* a,W q,int k){
    if(cap(q)<k)return 0;
    if(k==1)return q&-q;
    int vs[N],bounds[N],num=0,color=0;
    for(W left=q;left;){
        ++color;
        for(W z=left;z;){
            int v=lo(z); vs[num]=v;bounds[num++]=color;
            left^=bit(v);z&=left&a[v];
        }
    }
    while(num){
        --num;if(bounds[num]<k)return 0;
        int v=vs[num];q^=bit(v);
        W r=indep(a,q&~a[v],k-1);
        if(r)return r|bit(v);
    }
    return 0;
}
static int score(const State& s,W I,int limit){
    int cost=0;
    for(W z=I;z;){
        int v=lo(z);z&=z-1;
        if(s.h[v]&z)return 10000;
        cost+=pc(s.p[0][v]&z)+pc(s.p[1][v]&z);
        if(cost>=limit)return 10000;
    }
    return cost;
}
// Bounded optimization only chooses a branching clause; an exact oracle
// supplies a valid clause if the bounded search fails.
static void improve(const State& s,W q,W free,W I,int k,int cost,int& best,W& win){
    if(--sepsteps<=0)return;
    while(q && cap(q)>=k){
        if(cost+std::max(0,k-cap(q&free))>=best)return;
        W h=q&-q;q-=h;int v=lo(h);
        int c=cost+pc(s.p[0][v]&I)+pc(s.p[1][v]&I);
        if(c>=best)continue;
        if(k==1){best=c;win=I|h;}
        else improve(s,q&~s.h[v],free&~(s.p[0][v]|s.p[1][v]),I|h,k-1,c,best,win);
        if(best<=2||sepsteps<=0)return;
    }
}
static int dfs(State& s,int depth){
    ++nodes;
    if((nodes&7)==1 && Clock::now()>=deadline)return -1;
    filter(s);
    W upper[N];for(int i=0;i<N;i++)upper[i]=s.h[i]|s.p[0][i]|s.p[1][i];
    W I=indep(upper,ALL,B);
    if(I){++zeros;if(memory.size()<3000)memory.push_back(I);return 0;}
    int best=10000;
    W win=0;
    for(W x:seed){
        int val=score(s,x,best);if(val<best){best=val;win=x;}
    }
    for(int i=(int)memory.size()-1,used=0;i>=0 && used<150;i--,used++){
        int val=score(s,memory[i],best);if(val<best){best=val;win=memory[i];}
    }
    if(!win){
        win=indep(s.h,ALL,B);
        if(!win){answer=s;answerl=chosen;return 1;}
        best=score(s,win,10000);
    }
    if(best>2){
        sepsteps=depth<=1?120000:10000;
        improve(s,ALL,ALL,0,B,0,best,win);
    }
    if(memory.size()<3000)memory.push_back(win);
    struct Lit {int p,u,v,priority;};
    Lit options[2*B*B];int nopt=0;
    for(W z=win;z;){
        int u=lo(z);z&=z-1;
        for(int p=0;p<2;p++)for(W y=s.p[p][u]&z;y;y&=y-1){
            int v=lo(y),d=std::min(v-u,N-v+u);
            options[nopt++]={p,u,v,d};
        }
    }
    if(nopt!=best){std::fprintf(stderr,"bad projected clause\n");std::abort();}
    std::sort(options,options+nopt,[](Lit a,Lit b){return a.priority>b.priority;});
    ++branches;
    // Partition completions by their first true literal in this clause.
    for(int j=0;j<nopt;j++){
        Lit l=options[j];State child=s;
        take(child,l.p,l.u,l.v);
        chosen.push_back((l.p*N+l.u)*N+l.v);
        int r=dfs(child,depth+1);
        chosen.pop_back();
        if(r!=0)return r;
        erase(s.p[l.p],l.u,l.v);
    }
    return 0;
}
extern "C" void init(){
    for(int u=0;u<N;u++){
        add(base.h,u,(u+1)%N);
        for(int c=0;c<N;c++)if((c-B*u%N+N)%N<B)seed[c]|=bit(u);
        for(int v=u+1;v<N;v++){
            int d=std::min(v-u,N-v+u);
            if(d!=1&&d!=2&&d!=4){add(base.p[0],u,v);add(base.p[1],u,v);}
            for(int w=0;w<N;w++){
                W z=ALL;
                if(w!=u&&w!=v){
                    bool inside=(u<w&&w<v);
                    for(int x=0;x<N;x++)
                        if(x!=u&&x!=v && inside!=(u<x&&x<v))z&=~bit(x);
                }
                notcross[u][v][w]=z;
            }
        }
    }
}
extern "C" int run(int mask,int ms,unsigned long long* stats,int* out){
    State s=base;chosen.clear();memory.clear();
    for(int p=0;p<2;p++)for(int i=1;i<=8;i++)if(mask&(1<<(8*p+i-1))){
        int u=(p+N-i)%N,v=(p+4*i+1)%N;
        if(u>v)std::swap(u,v);
        take(s,p,u,v);chosen.push_back((p*N+u)*N+v);
    }
    nodes=zeros=branches=0;
    deadline=Clock::now()+std::chrono::milliseconds(ms);
    int r=dfs(s,0);
    stats[0]=nodes;stats[1]=zeros;stats[2]=branches;
    if(r==1){out[0]=answerl.size();std::copy(answerl.begin(),answerl.end(),out+1);}
    return r;
}
'''
cpp = os.path.join(tmp.name, "rewire.cpp")
so = os.path.join(tmp.name, "rewire.so")
with open(cpp, "w") as f: f.write(src)
subprocess.run(["c++","-std=c++17","-O3","-march=native","-shared","-fPIC",cpp,"-o",so],check=True)
lib=C.CDLL(so)
lib.init()
ll=C.c_ulonglong
stats=(ll*3)()
out=(C.c_int*200)()
lib.run.argtypes=[C.c_int,C.c_int,C.POINTER(ll),C.POINTER(C.c_int)]
lib.run.restype=C.c_int
n=47
old=[(p,tuple(sorted(((p-i)%n,(p+4*i+1)%n)))) for p in (0,1) for i in range(1,9)]
oldix={e:i for i,e in enumerate(old)}
maps=[]
for flip,s,a in itertools.product((0,1),(1,-1),range(n)):
    maps.append([oldix.get((p^flip,tuple(sorted(((s*u+a)%n,(s*v+a)%n)))),-1)
                 for p,(u,v) in old])
def images(mask):
    ix=[i for i in range(16) if mask>>i&1]
    return {sum(1<<g[i] for i in ix) for g in maps if all(g[i]>=0 for i in ix)}
def subsets(k):
    return [sum(1<<i for i in I) for I in itertools.combinations(range(8),k)]
four=subsets(4)
jobs=[x|(y<<8) for x in four for y in four]
membership=[sum(1<<j for j,K in enumerate(jobs) if K>>i&1) for i in range(16)]
alljobs=(1<<4900)-1
covered=0
def scope(K):
    z=alljobs
    while K:
        h=K&-K;z&=membership[h.bit_length()-1];K-=h
    return z
def cover(K):
    global covered
    for M in images(K):covered|=scope(M)
counts=Counter()
candidate=None
def solve(K,ms):
    global candidate
    res=lib.run(K,ms,stats,out)
    counts["nodes"]+=stats[0];counts["union_witnesses"]+=stats[1]
    counts[{0:"refuted",1:"found",-1:"timeout"}[res]]+=1
    if res==0:cover(K)
    if res==1:
        pages=[[],[]]
        for x in out[1:out[0]+1]:
            p,u=divmod(x//47,47);v=x%47;pages[p].append((u,v))
        # A smaller retention job can find a graph outside the target.
        import networkx as nx
        from functools import lru_cache
        H=nx.cycle_graph(47)
        for Q in pages:
            H.add_edges_from(Q)
            assert all(not(a<c<b<d or c<a<d<b) for (a,b),(c,d) in itertools.combinations(Q,2))
        A=[sum(1<<v for v in H[u]) for u in range(47)]
        def step(z):
            w=0
            while z:
                h=z&-z;w|=A[h.bit_length()-1];z-=h
            return w
        og=47
        for u in range(47):
            z=1<<u
            for d in range(1,og+1):
                z=step(z)
                if d%2 and z>>u&1:og=d;break
        @lru_cache(None)
        def number(z,k):
            if k==0:return 1
            if z.bit_count()<k:return 0
            h=z&-z
            return number(z^h,k)+number((z^h)&~A[h.bit_length()-1],k-1)
        alpha=next(k for k in range(23,0,-1) if number((1<<47)-1,k))
        assert alpha<=18 and og>=7
        candidate=(pages,og,alpha,[sum(p==q and e in pages[p] for q,e in old) for p in (0,1)])
    return res
rng=random.Random(47913)
def phase(r,s,ms,stop):
    tries=0
    tasks=[x|(y<<8) for x in subsets(r) for y in subsets(s)]
    rng.shuffle(tasks)
    while tasks and monotonic()<stop and covered!=alljobs and not candidate:
        # Among a random batch, test the subpattern covering the most
        # not-yet-excluded minimal retention patterns.
        batch=tasks[-40:];del tasks[-40:]
        items=[((scope(K)&~covered).bit_count(),K) for K in batch]
        items=[(a,K) for a,K in items if a]
        if not items:continue
        items.sort(reverse=True)
        for a,K in items:
            if monotonic()>=stop or candidate:break
            if scope(K)&~covered:
                solve(K,ms);tries+=1
    print((r,s,ms),"tested",tries,"covered",covered.bit_count(),
          "stats",dict(counts),"sec",round(monotonic()-start,1),flush=True)

phase(3,3,100,start+28)
phase(3,4,130,start+68)
phase(4,4,150,start+140)
phase(4,4,650,end)
raw=covered.to_bytes(613,"little")
print("FINAL coverage",covered.bit_count(),"stats",dict(counts),"candidate",candidate,flush=True)
print("LEX4x4 covered b85:",base64.b85encode(raw).decode(),flush=True)
tmp.cleanup()
```
