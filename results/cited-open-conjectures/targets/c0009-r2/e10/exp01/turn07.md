```python
import itertools as it
import math
import shutil
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path

import networkx as nx

# Exhaustively generate the joined-two-twin-class T branch, independently
# of the previous catalogue. Every side has masks 0, 1 and 2: mask 3
# makes a triangle; missing 1 or 2 makes a red 14-clique with that side.
# Vertices 0..2 are A0,A1,A2; 3..5 are B0,B1,B2; 6,7 are T0,T1.
es = [(i,3+j) for i in range(3) for j in range(3) if not (i&j)]
es += [(1,6),(4,6),(2,7),(5,7),(6,7)]
g = nx.Graph(es)
aut = [tuple(f[i] for i in range(8)) for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
cliques = list(nx.find_cliques(nx.complement(g)))
assert nx.is_connected(g) and all(d==3 for _,d in g.degree())
assert not sum(nx.triangles(g).values())
assert all(nx.has_path(g,i,j) and nx.shortest_path_length(g,i,j)<=2 for i,j in it.combinations(g,2))
sides = [(i,j,13-i-j) for i in range(1,12) for j in range(1,13-i)]
profiles = set()
for a,b in it.combinations_with_replacement(sides,2):
    for t in (1,2,3):
        w=a+b+(t,6-t)
        if max(sum(w[i] for i in q) for q in cliques)>13: continue
        if sum(w[i]*w[j] for i,j in es)<190: continue
        profiles.add(min(tuple(w[i] for i in p) for p in aut))
profiles=sorted(profiles)
print("joined-T unmarked profiles",len(profiles),"automorphisms",len(aut),flush=True)

# For each induced class subset containing a full red 13-clique, merge
# its blue twins. One impossible projection eliminates every parent.
# Canonicalize the small quotient once per class subset, not per profile.
cores=[]
def quotient(S):
    rows=[tuple(g.has_edge(i,j) for j in S) for i in S]
    uniq=list(dict.fromkeys(rows))
    group=[uniq.index(row) for row in rows]
    inds=[group.index(k) for k in range(len(uniq))]
    h=nx.Graph()
    h.add_nodes_from(range(len(uniq)))
    h.add_edges_from((i,j) for i,j in it.combinations(h,2) if uniq[i][inds[j]])
    for c,rep in enumerate(cores):
        if len(rep)!=len(h) or rep.number_of_edges()!=h.number_of_edges():continue
        maps=list(nx.isomorphism.GraphMatcher(rep,h).isomorphisms_iter())
        if maps:break
    else:
        c=len(cores);cores.append(h)
        maps=list(nx.isomorphism.GraphMatcher(h,h).isomorphisms_iter())
    return c,group,[tuple(f[i] for i in range(len(h))) for f in maps]

parents=defaultdict(set)
for k in range(4,9):
    for S in it.combinations(range(8),k):
        qs=[q for q in cliques if set(q)<=set(S)]
        if not qs:continue
        c,group,perms=quotient(S)
        for ix,w in enumerate(profiles):
            if not any(sum(w[i] for i in q)==13 for q in qs):continue
            u=[0]*len(cores[c])
            for i,j in zip(S,group):u[j]+=w[i]
            p=min(tuple(u[i] for i in f) for f in perms)
            parents[c,p].add(ix)
print("distinct induced weighted projections",len(parents),"quotient types",len(cores),flush=True)

src=r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
using B=unsigned char;
using V=B __attribute__((vector_size(32)));
using W=std::array<B,64>;
static int S,K=13,sz[10],red[10],limit;
static B lab[10],witness[32];
static unsigned long long tests,seeds;
static inline V load(const B*p){V v;std::memcpy(&v,p,32);return v;}
static inline bool fit(const W&w,int n){
    if(n<=13)return true;
    const V v=load(w.data()); V l=(v^v)+1,r=l;
    for(int d=1;d<n;d++){
        V y=__builtin_shufflevector(l,l,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,
                                          17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0);
        V edge=((v&load(w.data()+d))!=0);
        V a=(r+1)&edge,b=(y+1)&edge;
        l=(y>a)?y:a;r=(r>b)?r:b;
        if(d>=13 && (l[0]>13||r[n-1-d]>13))return false;
    }
    return true;
}
static inline W ins(const W&w,int n,int pos,int k,B v){
    W t=w;std::memmove(t.data()+pos+k,t.data()+pos,n-pos);
    std::memset(t.data()+pos,v,k);return t;
}
static inline bool test(const W&w,int n){
    if(++tests>(unsigned)limit)throw 1;
    return fit(w,n);
}
struct Caps{B a[33]{};};
static Caps cache[8192];
static bool ready[8192];
static const Caps& seedcaps(int m){
    if(!ready[m]){
        W w{};
        // bit 0 certifies red within the seed; bit 1 certifies red
        // to the extra class, whose label is 2.
        for(int i=0;i<13;i++)w[i]=1+2*((m>>i)&1);
        for(int g=0;g<=13;g++)
            for(int k=1;k<=13;k++){
                if(!fit(ins(w,13,g,k,2),13+k))break;
                cache[m].a[g]=k;
            }
        ready[m]=true;
    }
    return cache[m];
}
static void layer(const W&,int,int);
struct Gaps{
    int n,h,rest,tail[34]{};Caps cap{};
    void walk(const W&w,int g,int used){
        if(used==sz[h]){layer(w,n+used,rest);return;}
        if(g>n||used+tail[g]<sz[h])return;
        int low=std::max(0,sz[h]-used-tail[g+1]);
        // Try putting several twins together first; all distributions
        // still occur exactly once if this subproblem is exhausted.
        for(int k=std::min(sz[h]-used,int(cap.a[g]));k>=std::max(1,low);k--){
            W v=ins(w,n+used,g+used,k,lab[h]);
            if(!used||test(v,n+used+k))walk(v,g+1,used+k);
        }
        if(!low)walk(w,g+1,used);
    }
};
static void layer(const W&w,int n,int todo){
    if(!todo){
        for(int j=0;j<n;j++)
            for(int i=0;i<S;i++)if(lab[i]==w[j]){witness[j]=i;break;}
        throw 2;
    }
    Gaps best;unsigned long long bestscore=~0ull;
    for(int h=0;h<S;h++)if(todo>>h&1){
        Gaps a;a.n=n;a.h=h;a.rest=todo^(1<<h);
        if(n==13){
            int m=0;for(int j=0;j<n;j++)if(lab[h]&w[j])m|=1<<j;
            a.cap=seedcaps(m);
        }else{
            for(int g=0;g<=n;g++)for(int k=1;k<=sz[h];k++){
                if(!test(ins(w,n,g,k,lab[h]),n+k))break;
                a.cap.a[g]=k;
            }
        }
        for(int j=n;j>=0;j--)a.tail[j]=a.tail[j+1]+a.cap.a[j];
        if(a.tail[0]<sz[h])return;
        unsigned long long ways[14]={1};
        for(int j=0;j<=n;j++)
            for(int k=sz[h];k>0;k--)
                for(int t=1;t<=std::min(k,int(a.cap.a[j]));t++)ways[k]+=ways[k-t];
        if(ways[sz[h]]<bestscore){bestscore=ways[sz[h]];best=a;}
    }
    best.walk(w,0,0);
}
int main(){
    int q;
    while(scanf("%d%d%d",&S,&q,&limit)==3){
        int n=0;for(int i=0;i<S;i++){
            unsigned l;if(scanf("%d%u",sz+i,&l)!=2)return 3;
            lab[i]=l;n+=sz[i];
        }
        W w{};int m=0;
        for(int i=0;i<S;i++)if(q>>i&1)
            for(int t=0;t<sz[i];t++)w[m++]=lab[i];
        if(m!=13)return 4;
        std::sort(w.begin(),w.begin()+m);
        seeds=tests=0;int status=0;
        try{
            do{
                if(std::lexicographical_compare(w.rend()-m,w.rend(),w.begin(),w.begin()+m))continue;
                if(++seeds>(unsigned)limit)throw 1;
                layer(w,m,((1<<S)-1)^q);
            }while(std::next_permutation(w.begin(),w.begin()+m));
        }catch(int k){status=k;}
        printf("%d %llu %llu",status,seeds,tests);
        if(status==2){printf(" ");for(int j=0;j<n;j++)printf("%x",witness[j]);}
        puts("");fflush(stdout);
    }
}
"""

def exact(p,h):
    n=len(p); L={};R={};blue=set()
    for d in range(n):
        for i in range(n-d):
            j=i+d
            if not d:L[i,j]=R[i,j]=1;continue
            x,y=R[i,j-1],L[i+1,j]
            if h.has_edge(p[i],p[j]):L[i,j],R[i,j]=y,x;blue.add((i,j))
            else:L[i,j],R[i,j]=max(y,x+1),max(x,y+1)
    return max(L.values()),max(R.values()),blue

meta={}
for c,h in enumerate(cores):
    qs=[tuple(sorted(q)) for q in nx.find_cliques(nx.complement(h))]
    # Cover all red pairs, including twins, with <=8 intersection bits.
    need={(i,j) for i in h for j in h if i<=j and not h.has_edge(i,j)}
    cov=[{(i,j) for i in q for j in q if i<=j} for q in qs]
    sel=[]
    while need:
        k=max(range(len(qs)),key=lambda k:len(cov[k]&need))
        sel.append(qs[k]);need-=cov[k]
    assert len(sel)<=8
    labs=tuple(sum(1<<j for j,q in enumerate(sel) if i in q) for i in h)
    assert len(set(labs))==len(h)
    meta[c]=(qs,labs)

jobs=[]
for key,covered in parents.items():
    c,w=key
    qs,labs=meta[c]
    words,q=min((math.factorial(13)//math.prod(math.factorial(w[i]) for i in q),q)
                for q in qs if sum(w[i] for i in q)==13)
    # Smaller projections that cover many parents first. More vertices
    # per seed generally makes a negative result more likely.
    jobs.append((words/(len(covered)*(sum(w)-12)**2),key,sum(1<<i for i in q)))
jobs.sort()
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"projection.cpp").write_text(src)
    exe=str(path/"projection")
    subprocess.run([shutil.which("clang++") or shutil.which("g++"),"-O3","-march=native",
                    "-std=c++17",str(path/"projection.cpp"),"-o",exe],check=True)
    proc=subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    begin=time.monotonic();excluded=set();stats=Counter();retry=[];obstructions=[];hit=False
    for budget,batch in [(120000,jobs),(2500000,retry)]:
        for score,key,q in batch:
            if time.monotonic()-begin>252 or hit:break
            if parents[key]<=excluded:continue
            c,w=key;labs=meta[c][1]
            args=[len(w),q,budget]+[x for p in zip(w,labs) for x in p]
            proc.stdin.write(" ".join(map(str,args))+"\n");proc.stdin.flush()
            z=proc.stdout.readline().split()
            status,seeds,tests=map(int,z[:3])
            stats[budget,status]+=1
            if status==0:
                new=parents[key]-excluded
                excluded.update(new)
                obstructions.append((c,w,len(new)))
                if len(obstructions)<=15 or len(obstructions)%25==0:
                    print("OBSTRUCTION blue quotient",sorted(cores[c].edges()),"weights",w,
                          "seeds",seeds,"rank tests",tests,"new parents",len(new),
                          "covered",len(excluded),flush=True)
            elif status==1:
                if budget==120000:retry.append((score,key,q))
            else:
                p=tuple(int(x,16) for x in z[3])
                assert tuple(p.count(i) for i in range(len(w)))==w
                a,b,blue=exact(p,cores[c])
                assert max(a,b)<=13
                if len(p)==32:
                    mask=sum(1<<j for j,e in enumerate(it.combinations(range(32),2)) if e in blue)
                    t=sum((i,j) in blue and (j,k) in blue and (i,k) in blue
                          for i,j,k in it.combinations(range(32),3))
                    print("HIT",hex(mask),"blue edges",len(blue),"red ranks",a,b,
                          "blue triangles",t,"/ 4960",flush=True)
                    assert t==0
                    hit=True
        if hit or time.monotonic()-begin>252:break
    proc.stdin.close();assert proc.wait()==0
    print("counts (budget, 0=exhausted / 1=incomplete / 2=valid projection)",sorted(stats.items()))
    print("joined-T parents ruled out",len(excluded),"/",len(profiles),
          "full witness",hit,"obstructions",len(obstructions))
    print("excluded by blue edge count",sorted(Counter(
        sum(profiles[i][u]*profiles[i][v] for u,v in es) for i in excluded).items()))
```
