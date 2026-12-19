```python
import itertools as it
import math
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path

import networkx as nx

# Exhaust the densest non-C5 part of the two-T-type catalogue.
# The 200-edge profiles are all Wagner blow-ups. Generate them afresh
# from ALL marked core edges, not just ones leaving two joined T classes.
start = time.monotonic()
s = 8
E = {(i,j) for i,j in it.combinations(range(s),2) if 3 <= j-i <= 5}
g = nx.Graph(sorted(E))
Q = [tuple(sorted(q)) for q in nx.find_cliques(nx.complement(g))]
aut = [tuple(f[i] for i in range(s))
       for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
def comp(n,k):
    for c in it.combinations(range(1,n),k-1):
        yield tuple(b-a for a,b in zip((0,)+c,c+(n,)))
def canon(w):
    return min(tuple(w[i] for i in f) for f in aut)
rows = set()
for v in (3,4):
    A,B = tuple(sorted(g[0])),tuple(sorted(g[v]))
    T = tuple(sorted(set(g)-set(A)-set(B)))
    for a,b,t in it.product(comp(13,len(A)),comp(13,len(B)),comp(6,len(T))):
        w = [0]*8
        for i,k in zip(A+B+T,a+b+t): w[i]=k
        if sum(w[i]*w[j] for i,j in E) != 200: continue
        if max(sum(w[i] for i in q) for q in Q)>13: continue
        rows.add(canon(w))
assert len(rows)==26
labs=[sum(1<<j for j,q in enumerate(Q) if i in q) for i in range(8)]
assert len(Q)<=8 and len(set(labs))==8
print("Wagner 200-edge profiles:",len(rows),"seed clique masks:",labs,flush=True)

# Choose among full red 13-cliques, never discard a legal order.
# Gap lists for *every* remaining class are inherited from a parent:
# deleting inserted vertices projects any legal child gap to a legal
# parent gap. Consult the smallest lists first. Cap at one gap is tested
# by binary search because deleting twins preserves an obstruction-free order.
src=r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
using B=unsigned char;using V=B __attribute__((vector_size(32)));
using W=std::array<B,64>;using U=unsigned long long;using Clock=std::chrono::steady_clock;
static B lab[8];static int sz[8];static U tests,nodes,seeds,cuts;
static Clock::time_point deadline;static W witness;
static inline V load(const B*p){V v;std::memcpy(&v,p,32);return v;}
static inline bool fit(const W&w,int n){
    if((++tests&131071)==0&&Clock::now()>=deadline)throw 1;
    const V v=load(w.data());V l=(v^v)+1,r=l;
    for(int d=1;d<n;d++){
        V y=__builtin_shufflevector(l,l,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,
                                          17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0);
        V e=((v&load(w.data()+d))!=0);
        V a=(r+1)&e,b=(y+1)&e;
        l=(y>a)?y:a;r=(r>b)?r:b;
        if(d>=13&&(l[0]>13||r[n-d-1]>13))return false;
    }
    return true;
}
static inline W ins(const W&w,int n,int g,int k,B x){
    W t=w;std::memmove(t.data()+g+k,t.data()+g,n-g);std::memset(t.data()+g,x,k);return t;
}
struct Dom{B cap[8][33]{};};
static B cache[8192][14];static bool ready[8192];
static void seedcaps(int m){
    if(ready[m])return;
    W w{};for(int i=0;i<13;i++)w[i]=1+2*((m>>i)&1);
    for(int g=0;g<=13;g++){
        int lo=0,hi=13;
        while(lo<hi){
            int k=(lo+hi+1)/2;
            if(fit(ins(w,13,g,k,2),13+k))lo=k;else hi=k-1;
        }
        cache[m][g]=lo;
    }
    ready[m]=true;
}
static void layer(const W&,int,int,const Dom&);
struct Fill{
    int n,h,rest,target,tail[34]{},how[33]{};const Dom*dom;
    void walk(const W&w,int g,int used){
        if(used==target){
            // how[g..n] are zero here; propagate capacities across the
            // split gaps (remaining classes differ from the inserted class).
            Dom d{};int p=0;
            for(int j=0;j<=n;j++)
                for(int u=0;u<=((j<g)?how[j]:0);u++,p++)
                    for(int t=0;t<8;t++)if(rest>>t&1)d.cap[t][p]=dom->cap[t][j];
            layer(w,n+used,rest,d);return;
        }
        if(g>n||used+tail[g]<target)return;
        int lo=std::max(0,target-used-tail[g+1]);
        if(lo==0){how[g]=0;walk(w,g+1,used);}
        for(int k=std::max(1,lo);k<=std::min<int>(target-used,dom->cap[h][g]);k++){
            W v=ins(w,n+used,g+used,k,lab[h]);
            if(used&&!fit(v,n+used+k))break;
            how[g]=k;walk(v,g+1,used+k);
        }
        how[g]=0;
    }
};
static void layer(const W&w,int n,int todo,const Dom&prior){
    nodes++;
    if(!todo){witness=w;throw 2;}
    Dom dom=prior;int order[8],szord=0,capacity[8]{};
    for(int t=0;t<8;t++)if(todo>>t&1){
        order[szord++]=t;
        for(int j=0;j<=n;j++)capacity[t]+=dom.cap[t][j];
    }
    std::sort(order,order+szord,[&](int a,int b){
        return capacity[a]*sz[b]<capacity[b]*sz[a];
    });
    U best=~0ull;int h=-1;
    for(int ix=0;ix<szord;ix++){
        int t=order[ix];U ways[14]={1};int sum=0;
        if(n==13){
            int m=0;for(int i=0;i<13;i++)if(w[i]&lab[t])m|=1<<i;
            seedcaps(m);
            for(int j=0;j<=13;j++)dom.cap[t][j]=std::min<int>(sz[t],cache[m][j]);
        }else for(int j=0;j<=n;j++){
            int hi=dom.cap[t][j];if(!hi)continue;
            if(!fit(ins(w,n,j,1,lab[t]),n+1)){dom.cap[t][j]=0;continue;}
            int lo=1;
            while(lo<hi){
                int k=(lo+hi+1)/2;
                if(fit(ins(w,n,j,k,lab[t]),n+k))lo=k;else hi=k-1;
            }
            dom.cap[t][j]=lo;
        }
        for(int j=0;j<=n;j++)sum+=dom.cap[t][j];
        if(sum<sz[t]){cuts++;return;}
        for(int j=0;j<=n;j++)if(dom.cap[t][j])
            for(int q=sz[t];q>0;q--)
                for(int k=1;k<=std::min<int>(q,dom.cap[t][j]);k++)ways[q]+=ways[q-k];
        if(ways[sz[t]]<best){best=ways[sz[t]];h=t;}
    }
    Fill f;f.n=n;f.h=h;f.target=sz[h];f.rest=todo^(1<<h);f.dom=&dom;
    for(int j=n;j>=0;j--)f.tail[j]=f.tail[j+1]+dom.cap[h][j];
    f.walk(w,0,0);
}
int main(){
    int q,ms;while(scanf("%d%d",&q,&ms)==2){
        W w{};int n=0;Dom dom{};
        for(int i=0;i<8;i++){
            int x;if(scanf("%d%d",sz+i,&x)!=2)return 3;lab[i]=x;
            if(q>>i&1)for(int j=0;j<sz[i];j++)w[n++]=lab[i];
            else std::fill_n(dom.cap[i],14,sz[i]);
        }
        if(n!=13)return 4;
        std::sort(w.begin(),w.begin()+n);
        deadline=Clock::now()+std::chrono::milliseconds(ms);tests=seeds=nodes=cuts=0;int status=0;
        try{
            do{
                if(std::lexicographical_compare(w.rend()-n,w.rend(),w.begin(),w.begin()+n))continue;
                seeds++;layer(w,13,255^q,dom);
            }while(std::next_permutation(w.begin(),w.begin()+n));
        }catch(int k){status=k;}
        printf("%d %llu %llu %llu %llu",status,seeds,tests,nodes,cuts);
        if(status==2){
            printf(" ");for(int j=0;j<32;j++)
                for(int i=0;i<8;i++)if(witness[j]==lab[i])printf("%d",i);
        }
        puts("");fflush(stdout);
    }
}
"""

def seed_choices(w):
    choices=[]
    for q in Q:
        if sum(w[i] for i in q)!=13:continue
        ways=math.factorial(13)//math.prod(math.factorial(w[i]) for i in q)
        # Tightest next class, then seed cost; ties deterministic.
        tight=min(sum(w[i] for i in q if tuple(sorted((i,t))) in E)
                  for t in range(8) if t not in q)
        choices.append((ways,tight,sum(1<<i for i in q)))
    return sorted(choices)

with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"dense.cpp").write_text(src)
    exe=str(path/"dense")
    subprocess.run([shutil.which("clang++") or shutil.which("g++"),"-O3","-march=native",
                    "-std=c++17",str(path/"dense.cpp"),"-o",exe],check=True)
    proc=subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    left=sorted(rows,key=lambda w:(seed_choices(w)[0],w))
    excluded=set();hit=False
    for attempt,ms in enumerate((4600,13000,38000)):
        pending=[w for w in left if w not in excluded]
        for j,w in enumerate(pending):
            remaining=251-(time.monotonic()-start)
            if remaining<1 or hit:break
            opts=seed_choices(w);q=opts[min(attempt,len(opts)-1)][2]
            args=[q,min(ms,int(remaining*1000))]+[v for pair in zip(w,labs) for v in pair]
            proc.stdin.write(" ".join(map(str,args))+"\n");proc.stdin.flush()
            ans=proc.stdout.readline().split()
            stat,seeds,checks,nodes,cuts=map(int,ans[:5])
            print("weights",w,"seed",q,("EXHAUSTED","INCOMPLETE","HIT")[stat],
                  "seeds/tests/layers/capacity_prunes",seeds,checks,nodes,cuts,flush=True)
            if stat==0:excluded.add(w)
            if stat==2:
                p=tuple(map(int,ans[5]))
                assert tuple(p.count(i) for i in range(8))==w
                blue={(i,j) for i,j in it.combinations(range(32),2) if tuple(sorted((p[i],p[j]))) in E}
                l,r={},{}
                for d in range(32):
                    for i in range(32-d):
                        j=i+d
                        if not d:l[i,j]=r[i,j]=1;continue
                        x,y=r[i,j-1],l[i+1,j]
                        l[i,j],r[i,j]=(y,x) if (i,j) in blue else (max(y,x+1),max(x,y+1))
                tris=sum((i,j) in blue and (i,k) in blue and (j,k) in blue
                         for i,j,k in it.combinations(range(32),3))
                mask=sum(1<<j for j,e in enumerate(it.combinations(range(32),2)) if e in blue)
                print("COUNTEREXAMPLE mask",hex(mask),"blue edges",len(blue),
                      "max red ranks",max(l.values()),max(r.values()),"triangles",tris,"/ 4960",flush=True)
                assert max(max(l.values()),max(r.values()))<=13 and tris==0 and len(blue)==200
                hit=True
        if hit or len(excluded)==26 or time.monotonic()-start>250:break
    print("density-200 Wagner graphs excluded",len(excluded),"/ 26;",
          "unresolved",sorted(rows-excluded),"hit",hit,flush=True)
    proc.stdin.close();assert proc.wait()==0
```
