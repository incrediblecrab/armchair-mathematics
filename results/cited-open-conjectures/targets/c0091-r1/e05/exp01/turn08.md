```python
import itertools as I, tempfile, subprocess
from collections import Counter, defaultdict
from pathlib import Path
import numpy as np
import networkx as nx

def fragments():
    yield 4,[(0,1),(1,2),(2,3),(3,0)]
    layer=[((0,1),)*3,((0,0),(0,1),(1,1))]
    for n in (2,4,6,8):
        new=[]; buckets=defaultdict(list)
        def add(E):
            E=tuple(sorted(tuple(sorted(e)) for e in E)); G=nx.Graph()
            for e,m in Counter(E).items(): G.add_edge(*e,m=str(m))
            k=nx.weisfeiler_lehman_graph_hash(G,edge_attr='m')
            if any(nx.is_isomorphic(G,H,edge_match=lambda a,b:a['m']==b['m']) for H in buckets[k]):return
            new.append(E); buckets[k].append(G)
        for E in layer:
            B=sorted(set(E)); G=nx.Graph()
            for e,m in Counter(E).items(): G.add_edge(*e,m=m)
            perms={tuple(B.index(tuple(sorted((p[a],p[b])))) for a,b in B)
                   for p in nx.algorithms.isomorphism.GraphMatcher(
                       G,G,edge_match=lambda a,b:a['m']==b['m']).isomorphisms_iter()}
            seen=set()
            for sub in I.combinations_with_replacement(range(len(E)),4):
                z=Counter(sub); groups=defaultdict(list)
                for i,e in enumerate(E): groups[e].append(z[i])
                key=tuple(tuple(sorted(groups[e])) for e in B)
                if key in seen or any((a==b and min(L)<2) or L.count(0)>1
                                      for (a,b),L in zip(B,key)):continue
                seen.update(tuple(key[i] for i in p) for p in perms)
                edges=[]; t=n
                for (a,b),L in zip(B,key):
                    for k in L:
                        path=[a,*range(t,t+k),b]
                        edges.extend(zip(path,path[1:])); t+=k
                yield n+4,edges
            if n==8:continue
            for i,(a,b) in enumerate(E):
                R=E[:i]+E[i+1:]
                add(R+((a,n),(n,b),(n,n+1),(n+1,n+1)))
                add(R+((a,n),(n,n+1),(n,n+1),(n+1,b)))
                for j in range(i+1,len(E)):
                    c,d=E[j]
                    add(E[:i]+E[i+1:j]+E[j+1:]+((a,n),(n,b),(c,n+1),(n+1,d),(n,n+1)))
        layer=new

def pats(s=()):
    if len(s)==8:
        yield s;return
    for a in range(min(4,max(s,default=-1)+2)):
        if len(s)<4 or a!=s[len(s)-4]:yield from pats(s+(a,))
def canon(s):
    d={};return tuple(d.setdefault(x,len(d)) for x in s)
P=list(pats()); ix={p:i for i,p in enumerate(P)}; ports=list(I.permutations(range(4)))
perm=np.array([[ix[canon(tuple(p[i] for i in r)+tuple(p[i+4] for i in r))] for p in P] for r in ports])
def line(x):return ' '.join(map(str,x))
def run(cpp,inp):
    with tempfile.TemporaryDirectory() as d:
        w=Path(d);(w/'x.cpp').write_text(cpp)
        subprocess.run(['g++','-O3','-std=c++17',str(w/'x.cpp'),'-o',str(w/'x')],check=True)
        return subprocess.run([str(w/'x')],input=('\n'.join(inp)+'\n').encode(),capture_output=True,check=True).stdout
F=list(fragments())
T=np.frombuffer(run(r'''
#include <algorithm>
#include <cassert>
#include <cstdio>
using namespace std;
int raw[65536],can[65536],g[12][3],deg[12],n,np,col[12];unsigned char tab[868];
unsigned seen[1<<24],stamp;
void dfs(int i,int used){
 if(i==n){
  int own=0,m[4];
  for(int j=0;j<4;j++){int v=n-4+j,a=col[g[v][0]],b=col[g[v][1]];own=4*own+col[v];
   m[j]=a==b?15^(1<<a)^(1<<col[v]):(1<<a)|(1<<b);}
  unsigned k=own;for(int a:m)k=(k<<4)|a;
  if(seen[k]==stamp)return;seen[k]=stamp;
  for(int a=m[0];a;a&=a-1)for(int b=m[1];b;b&=b-1)
   for(int c=m[2];c;c&=c-1)for(int d=m[3];d;d&=d-1)
    tab[raw[(((own*4+__builtin_ctz(a))*4+__builtin_ctz(b))*4+__builtin_ctz(c))*4+__builtin_ctz(d)]]=1;
  return;
 }
 int m=(1<<min(4,used+1))-1;
 for(int k=0;k<deg[i];k++){
  int u=g[i][k];if(u<i)m&=~(1<<col[u]);
  if(deg[u]==3){int a=-1,b=-1;for(int h=0;h<3;h++)if(g[u][h]<i){b=a;a=col[g[u][h]];}
   if(b!=-1)m&=a==b?~(1<<a):(1<<a)|(1<<b);}
 }
 while(m){int a=__builtin_ctz(m);m&=m-1;col[i]=a;dfs(i+1,max(used,a+1));}
}
int main(){
 assert(scanf("%d",&np)==1 && np==868);
 for(int j=0;j<np;j++){int k=0,a;for(int i=0;i<8;i++){assert(scanf("%d",&a)==1);k=4*k+a;}can[k]=j;}
 for(int k=0;k<65536;k++){int h=0,m[4]={-1,-1,-1,-1},s=0;
  for(int j=14;j>=0;j-=2){int a=(k>>j)&3;if(m[a]<0)m[a]=s++;h=4*h+m[a];}raw[k]=can[h];}
 int nf;assert(scanf("%d",&nf)==1);
 while(nf--){int ne;assert(scanf("%d%d",&n,&ne)==2);fill(deg,deg+n,0);
  while(ne--){int a,b;assert(scanf("%d%d",&a,&b)==2);g[a][deg[a]++]=b;g[b][deg[b]++]=a;}
  stamp++;fill(tab,tab+np,0);dfs(0,0);fwrite(tab,1,np,stdout);}
}
''',[str(len(P)),*map(line,P),str(len(F)),*(line([n,len(E),*(a for e in E for a in e)]) for n,E in F)]),
np.uint8).reshape(len(F),len(P))
def bits(row):return int.from_bytes(np.packbits(row,bitorder='little'),'little')
minimum=[]; reps=[]; seen=set()
for i in np.argsort(T.sum(1),kind='stable'):
    if not T[i].any():continue
    orbit={bits(r) for r in T[i][perm]};r=next(iter(orbit))
    if r in seen:continue
    seen.update(orbit)
    if any((m&r)==m for m in minimum):continue
    reps.append(i);minimum.extend(orbit)
assert (len(reps),len(minimum))==(374,6384)
A=T[reps]; core=np.all(A[:,perm],axis=1)
print("S4 core size quantiles",np.quantile(core.sum(1),[0,.01,.05,.1,.25,.5,.75,1]).tolist(),
      "empty",sum(~core.any(1)),flush=True)
# Build surrogates: on a given piece impose the common relation of a subgroup
# of port permutations. Pick the largest subgroup giving a useful-size relation.
def mul(a,b):return tuple(a[i] for i in b)
one=tuple(range(4))
subgroups={frozenset([one])}; pending=list(subgroups)
while pending:
    H=pending.pop()
    for r in ports:
        if r in H:continue
        L=set(H)|{r}
        while True:
            M={mul(a,b) for a in L for b in L}
            if M==L:break
            L=M
        K=frozenset(L)
        if K not in subgroups:subgroups.add(K);pending.append(K)
subgroups=sorted([sorted(ports.index(r) for r in H) for H in subgroups],key=lambda H:(-len(H),H))
cores=[np.all(A[:,perm[H]],axis=1) for H in subgroups]
scores=np.array([v.sum(1) for v in cores])
choices={}
for target in (1,8,16,24,32,48,64):
    orbitpool=set();stats=Counter()
    for i,orig in enumerate(A):
        cut=min(int(orig.sum()),target)
        good=np.flatnonzero(scores[:,i]>=cut)
        size=len(subgroups[good[0]])
        h=max((h for h in good if len(subgroups[h])==size),key=lambda h:scores[h,i])
        row=cores[h][i];stats[size]+=1
        orbitpool.update(bits(r) for r in row[perm])
    mins=[]
    for r in sorted(orbitpool,key=lambda x:(x.bit_count(),x)):
        if not any((m&r)==m for m in mins):mins.append(r)
    print("minimum core size",target,"subgroup orders",sorted(stats.items()),
          "distinct ordered surrogates",len(orbitpool),"minimal",len(mins),
          "size range",(mins[0].bit_count(),mins[-1].bit_count()),flush=True)
    choices[target]=mins

# An alternative, equivariant partition: first greedily cover rows by rich
# S4-invariant common relations, then handle the exceptions with smaller groups.
# Test whether each five-tuple of the resulting synthetic constraints closes.
V=np.array([np.unpackbits(np.frombuffer(m.to_bytes(109,'little'),np.uint8),bitorder='little')[:868] for m in minimum])
def cluster_invariant(limit,threshold):
    rem=np.arange(len(A)); out=[]
    while len(rem):
        sub=rem
        while len(sub):
            count=core[sub].sum(0); meet=count==len(sub)
            if meet.sum()>=limit:break
            count[meet]=0;p=count.argmax()
            if count[p]==0:sub=sub[:0];break
            sub=sub[core[sub,p]]
        if len(sub)<threshold:break
        out.append(bits(core[sub].all(0)))
        rem=np.setdiff1d(rem,sub,assume_unique=True)
    return out,rem
for limit in (8,16,24,32,48):
    gs,rem=cluster_invariant(limit,1)
    print("symmetric cover",limit,"classes",len(gs),"uncovered orbit types",len(rem),flush=True)

# For each pair (A,B) of four-terminal fragments, the six outside edges
# get a state when the internal edge is joined. Seek a fixed small list
# of six-edge states which hits every possible pair, and then separately
# test whether a triangle of fragments can realize the reverse of such states.
# As a first stronger reduction, examine two-port fixing of a terminal
# and one other port: a single-port-fixed acceptance family can be
# made into an equi-support hierarchy on the 3 unassigned edges.
 pair_dummy=0
# Try independent symmetric anchors at ALL FIVE slots. A positive result
# on any surrogate tuple certifies supersets irrespective of port order.
pair=list(I.permutations(range(4),2)); inv=[pair.index((b,a)) for a,b in pair]
def lit(p,f):
    return tuple(pair.index((f[p[i]],f[p[4+i]])) for i in range(4))
idx={lit(p,f):j for j,p in enumerate(P) for f in I.permutations(range(4))}
tab=np.array([idx[r] for r in I.product(range(12),repeat=4)],np.int32)
norm=[sum(x*12**(3-i) for i,x in enumerate(lit(p,range(4)))) for p in P]
G,rem=cluster_invariant(32,1)
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
struct T{vector<int> pre[4][1728];bool row[20736]={};};
int id[20736],nf[868],inv[12],pw[]={1,12,144,1728,20736},N;vector<T> ts;
using Ar=array<int,5>;
bool go(int v,const Ar &b,Ar pre){
 if(v==4)return ts[b[4]].row[pre[4]];
 auto &s=ts[b[v]];for(int r:s.pre[v][pre[v]]){
  auto next=pre;bool ok=true;
  for(int u=4;u>v;u--){next[u]=12*pre[u]+inv[r%12];r/=12;
   auto &t=ts[b[u]]; if(v==3?!t.row[next[u]]:t.pre[v+1][next[u]].empty()){ok=false;break;}}
  if(ok&&go(v+1,b,next))return true;
 }return false;
}
int main(){
 for(int &x:id)assert(scanf("%d",&x)==1);for(int &x:nf)assert(scanf("%d",&x)==1);
 for(int &x:inv)assert(scanf("%d",&x)==1);assert(scanf("%d",&N)==1);
 ts.resize(N);
 for(auto &t:ts){int k,p;assert(scanf("%d",&k)==1);bool incl[868]={};
 while(k--){assert(scanf("%d",&p)==1);incl[p]=true;t.pre[0][0].push_back(nf[p]);}
 for(int r=0;r<20736;r++)if(incl[id[r]]){t.row[r]=true;for(int d=1;d<4;d++)t.pre[d][r/pw[4-d]].push_back(r);}}
 long long tests=0,bad=0;
 for(int a=0;a<N;a++)for(int b=a;b<N;b++)for(int c=b;c<N;c++)for(int d=c;d<N;d++)for(int e=d;e<N;e++){
  ++tests;if(!go(0,{a,b,c,d,e},{})){if(bad<10)printf("symmetric surrogate miss %d %d %d %d %d\n",a,b,c,d,e);++bad;}}
 printf("symmetric multisets tested %lld coarse failures %lld\n",tests,bad);
}
'''
rows=lambda m:[j for j in range(868) if (m>>j)&1]
print(run(cpp,[line(tab),line(norm),line(inv),str(len(G)),*(line([m.bit_count(),*rows(m)]) for m in G)]).decode(),
      flush=True)
```
