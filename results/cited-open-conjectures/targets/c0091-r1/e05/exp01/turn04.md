```python
import itertools as it, tempfile, subprocess, time
from pathlib import Path
from collections import Counter, defaultdict
import networkx as nx
import numpy as np
from pysat.solvers import Solver

def fragments():
    yield 4, [(0,1),(1,2),(2,3),(3,0)]
    layer=[((0,1),)*3, ((0,0),(0,1),(1,1))]
    for n in (2,4,6,8):
        new=[]; buckets=defaultdict(list)
        def add(E):
            E=tuple(sorted(tuple(sorted(e)) for e in E)); G=nx.Graph()
            for e,m in Counter(E).items(): G.add_edge(*e,m=str(m))
            k=nx.weisfeiler_lehman_graph_hash(G,edge_attr='m')
            if any(nx.is_isomorphic(G,H,edge_match=lambda a,b:a['m']==b['m']) for H in buckets[k]): return
            new.append(E); buckets[k].append(G)
        for E in layer:
            B=sorted(set(E)); G=nx.Graph()
            for e,m in Counter(E).items(): G.add_edge(*e,m=m)
            perms={tuple(B.index(tuple(sorted((p[a],p[b])))) for a,b in B)
                   for p in nx.algorithms.isomorphism.GraphMatcher(
                       G,G,edge_match=lambda a,b:a['m']==b['m']).isomorphisms_iter()}
            seen=set()
            for sub in it.combinations_with_replacement(range(len(E)),4):
                z=Counter(sub); groups=defaultdict(list)
                for i,e in enumerate(E): groups[e].append(z[i])
                key=tuple(tuple(sorted(groups[e])) for e in B)
                if key in seen or any((a==b and min(L)<2) or L.count(0)>1
                                      for (a,b),L in zip(B,key)): continue
                seen.update(tuple(key[i] for i in p) for p in perms)
                edges=[]; t=n
                for (a,b),L in zip(B,key):
                    for k in L:
                        path=[a,*range(t,t+k),b]
                        edges.extend(zip(path,path[1:])); t+=k
                yield n+4,edges
            if n==8: continue
            for i,(a,b) in enumerate(E):
                R=E[:i]+E[i+1:]
                add(R+((a,n),(n,b),(n,n+1),(n+1,n+1)))
                add(R+((a,n),(n,n+1),(n,n+1),(n+1,b)))
                for j in range(i+1,len(E)):
                    c,d=E[j]
                    add(E[:i]+E[i+1:j]+E[j+1:]+((a,n),(n,b),(c,n+1),(n+1,d),(n,n+1)))
        layer=new

def patterns(q,s=()):
    if len(s)==8:
        yield s; return
    for a in range(min(q,max(s,default=-1)+2)):
        if len(s)<4 or a!=s[len(s)-4]: yield from patterns(q,s+(a,))

def solver(n,E,q):
    X=lambda v,a: 1+v*q+a
    g=[[] for v in range(n+4)]; C=[]
    for v in range(n+4):
        C.append([X(v,a) for a in range(q)])
        C.extend([-X(v,a),-X(v,b)] for a,b in it.combinations(range(q),2))
    for u,v in it.chain(E,((n-4+j,n+j) for j in range(4))):
        g[u].append(v); g[v].append(u)
        C.extend([-X(u,a),-X(v,a)] for a in range(q))
    bad=[t for t in it.product(range(q),repeat=3) if len(set(t))!=2]
    for v in range(n):
        assert len(g[v])==3
        C.extend([-X(u,a) for u,a in zip(g[v],t)] for t in bad)
    return Solver(name='g4',bootstrap_with=C)

def assumptions(n,q,p):
    return [1+(n-4+i)*q+a for i,a in enumerate(p)]

P=list(patterns(4)); ix={p:i for i,p in enumerate(P)}
def canon(t):
    d={}; return tuple(d.setdefault(x,len(d)) for x in t)
perm=np.array([[ix[canon(tuple(p[i] for i in r)+tuple(p[i+4] for i in r))]
                for p in P] for r in it.permutations(range(4))])
plant=(0,0,0,0,1,2,3,4)
allrows=set(); cnt=Counter(); A4={n:[assumptions(n,4,p) for p in P] for n in (4,6,8,10,12)}
for n,E in fragments():
    with solver(n,E,5) as s:
        if not s.solve(assumptions=assumptions(n,5,plant)): continue
    cnt[n]+=1
    with solver(n,E,4) as s:
        v=np.array([s.solve(assumptions=t) for t in A4[n]],dtype=np.uint8)
    allrows.update(x.tobytes() for x in np.packbits(v[perm],axis=1,bitorder='little'))
V=np.unpackbits(np.frombuffer(b''.join(sorted(allrows)),np.uint8).reshape(len(allrows),-1),
                axis=1,bitorder='little')[:,:len(P)].copy()
print("planted fragment counts",sorted(cnt.items()),"distinct ordered four-tables",len(V),
      "max single-pattern support",int(V.sum(0).max()),flush=True)
assert sum(cnt.values())==548 and len(V)==9972

def cluster(V,k):
    rem=np.arange(len(V)); groups=[]; weights=[]
    while len(rem):
        sub=rem
        while True:
            cnt=V[sub].sum(0); meet=cnt==len(sub)
            if np.count_nonzero(meet)>=k: break
            cnt[meet]=0; p=cnt.argmax()
            assert cnt[p]>0
            sub=sub[V[sub,p]!=0]
        groups.append(meet); weights.append(len(sub))
        rem=np.setdiff1d(rem,sub,assume_unique=True)
    return np.array(groups,np.uint8),weights

# Tables are keyed by both literal ends of each edge. At slot i the table reads
# neighbours i+1,...,i+4 modulo 5. During the join, assign slots in order 0..4.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <vector>
using namespace std;
struct T {
 vector<array<int,4>> rows;
 vector<int> first;
 vector<vector<int>> idx[5];
 T(){int s=1;for(int j=0;j<=4;j++){idx[j].resize(s);s*=12;}}
};
int code(int a,int b){assert(a!=b);return 3*a+b-(b>a);}
int rev[12],ns[5][4],cur[5],nr,ng,cap;
vector<T> ts[5];
vector<int> st, weights;
long long trials=0,miss=0,covered=0,tuples=0,firstmiss=0;
array<int,5> choice;
bool expired=false;
chrono::steady_clock::time_point startt;
bool join(int v,array<int,5> pre){
 auto &t=ts[v][choice[v]];
 if(v==4) return !t.idx[4][pre[v]].empty();
 auto &cand=(v==0?t.first:t.idx[v][pre[v]]);
 for(int z:cand){
  auto &r=t.rows[z]; auto next=pre;bool ok=true;
  for(int j=v+1;j<5;j++){
   next[j]=12*pre[j]+rev[r[j-1]];
   if(ts[j][choice[j]].idx[v+1][next[j]].empty()){ok=false;break;}
  }
  if(ok && join(v+1,next))return true;
 }
 return false;
}
void visit(int v){
 if(expired)return;
 if(v!=5){for(int i=0;i<ng && !expired;i++){choice[v]=i;visit(v+1);}return;}
 int orbit=1;
 for(int shift=1;shift<5;shift++){
  auto z=choice;rotate(z.begin(),z.begin()+shift,z.end());
  if(z<choice)return;
  if(z!=choice)orbit=5;
 }
 if((trials%1024)==0 &&
     chrono::duration<double>(chrono::steady_clock::now()-startt).count()>cap){
  expired=true;return;
 }
 ++trials; tuples+=orbit;
 if(!join(0,{})){
  miss+=orbit;
  if(firstmiss++<5){printf("coarse misses:");for(int x:choice)printf(" %d",x);puts("");}
 }
}
int main(){
 assert(scanf("%d%d%d",&nr,&ng,&cap)==3);
 for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)rev[code(a,b)]=code(b,a);
 vector<array<int,8>> pats(nr);
 for(auto &p:pats)for(auto &a:p)assert(scanf("%d",&a)==1);
 for(int v=0;v<5;v++)ts[v].resize(ng);
 for(int h=0;h<ng;h++){
  int count;assert(scanf("%d",&count)==1);
  while(count--){
   int k;assert(scanf("%d",&k)==1);auto p=pats[k];int np=*max_element(p.begin(),p.end())+1;
   array<int,4> f={0,1,2,3};
   do{
    if(!is_sorted(f.begin()+np,f.end()))continue;
    for(int v=0;v<5;v++){
     auto &t=ts[v][h];array<int,4> r;int j=0;
     for(int u=0;u<5;u++)if(u!=v){
      int a=(u-v+5)%5-1;r[j++]=code(f[p[a]],f[p[4+a]]);
     }
     int z=t.rows.size();t.rows.push_back(r);int pr=0;
     if(v==0 && is_sorted(f.begin(),f.end()))t.first.push_back(z);
     for(int j=0;j<=4;j++){if(j==v || (v>0 && j>=1 && j<=v))t.idx[j][pr].push_back(z);
                            if(j<4)pr=12*pr+r[j];}
    }
   }while(next_permutation(f.begin(),f.end()));
  }
 }
 startt=chrono::steady_clock::now();visit(0);
 printf("groups %d cyclic reps tested %lld labelled tested %lld labelled inconclusive %lld completed %d\n",
 ng,trials,tuples,miss,!expired);
}
'''
with tempfile.TemporaryDirectory() as d:
    w=Path(d); (w/'join.cpp').write_text(cpp)
    subprocess.run(['g++','-std=c++17','-O3',str(w/'join.cpp'),'-o',str(w/'join')],check=True)
    for k in (8,20,40):
        G,weights=cluster(V,k)
        print("target",k,"groups",len(G),"sizes",weights[:50],"common-pattern sizes",
              G.sum(1).tolist()[:50],flush=True)
        if len(G)>40: continue
        inp=[f'{len(P)} {len(G)} 28',*(' '.join(map(str,p)) for p in P)]
        for row in G:
            idx=np.flatnonzero(row);inp.append(' '.join(map(str,[len(idx),*idx])))
        subprocess.run([str(w/'join')],input=('\n'.join(inp)+'\n').encode(),check=True)
```
