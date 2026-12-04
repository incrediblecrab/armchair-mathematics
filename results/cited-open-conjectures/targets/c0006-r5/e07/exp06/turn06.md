```python
import itertools as I
import json
import shutil
import subprocess
import tempfile
import warnings
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx

warnings.filterwarnings("ignore", category=UserWarning, module="networkx")
# N=27 and N=29 already have witnesses. Reconstruct N=30 with up to
# three residual twin classes. Retain the root when imposing weights.
N,D,E=30,12,171
cores=[]; autom=[]; buckets=defaultdict(list); roots=set()
for r in (1,2,3):
    for X in nx.graph_atlas_g():
        if len(X)!=r or any(nx.triangles(X).values()): continue
        xm=[sum(1<<j for j in X[i]) for i in range(r)]
        independent=[s for s in range(1,1<<r) if all(not(s>>i&1 and s&xm[i]) for i in range(r))]
        sides=[(0,)+s for k in range(len(independent)+1) for s in I.combinations(independent,k)
               if all(any(t>>i&1 for t in s) for i in range(r))]
        for A,B in I.combinations_with_replacement(sides,2):
            a,b=r,r+len(A); v=b+len(B)
            g=xm[:]+[0]*(v-r)
            def link(i,j):
                g[i]|=1<<j;g[j]|=1<<i
            for off,side in ((a,A),(b,B)):
                for j,s in enumerate(side,off):
                    for i in range(r):
                        if s>>i&1:link(i,j)
            for i,s in enumerate(A,a):
                for j,t in enumerate(B,b):
                    if not s&t:link(i,j)
            if len(set(g))<v or any(not(g[i]>>j&1 or g[i]&g[j]) for i in range(v) for j in range(i)):continue
            H=nx.Graph()
            H.add_nodes_from(range(v))
            H.add_edges_from((i,j) for i in range(v) for j in range(i) if g[i]>>j&1)
            key=(v,tuple(sorted(map(int.bit_count,g))),nx.weisfeiler_lehman_graph_hash(H))
            for ci in buckets[key]:
                gm=nx.isomorphism.GraphMatcher(H,cores[ci])
                if gm.is_isomorphic():break
            else:
                ci=len(cores);cores.append(H);buckets[key].append(ci)
                autom.append([tuple(p[i] for i in range(v))
                              for p in nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter()])
                gm=nx.isomorphism.GraphMatcher(H,H);assert gm.is_isomorphic()
            A0=gm.mapping[a];B0=gm.mapping[b]
            roots.add((ci,)+min(tuple(sorted((p[A0],p[B0]))) for p in autom[ci]))
print("reconstructed twin-free cores",len(cores),"inequivalent anchor edges",len(roots),flush=True)

# Branch on positive weights in the three disjoint blocks, enforcing the
# chosen degree sum is maximum, all independent sets weigh <=12, and
# the deficit sum relative to degree 12 is <=18. All arithmetic is integer.
source=r'''
#include <algorithm>
#include <cstdio>
#include <vector>
#include <numeric>
using namespace std;
int v,ci,g[32],w[32],d[32],ord[32],bl[32],rem[3],a,b,sumroot,nc,cl[2048],sl[2048];
vector<int> inc[32];long long nodes,leaves;
int pc(int x){return __builtin_popcount((unsigned)x);}
void dfs(int k,int e){
 ++nodes;
 if(k==v){
   if(e<171)return;
   for(int i=0;i<v;i++)for(int s=g[i]&((1<<i)-1);s;s&=s-1)
     if(d[i]+d[__builtin_ctz(s)]>sumroot)return;
   printf("W %d",ci);for(int i=0;i<v;i++)printf(" %d",w[i]);puts("");++leaves;return;
 }
 int caps[32]={},room[3]={},freebits=0;
 for(int h=k;h<v;h++){
   int i=ord[h],z=rem[bl[i]];for(int c:inc[i])z=min(z,sl[c]);
   caps[i]=z;room[bl[i]]+=z;if(z)freebits|=1<<i;
 }
 for(int h=0;h<3;h++)if(room[h]<rem[h])return;
 int dl=0,eg=0;
 for(int i=0;i<v;i++){
   int av[3]={};for(int m=g[i]&freebits;m;m&=m-1){int j=__builtin_ctz(m);av[bl[j]]+=caps[j];}
   int up=d[i];for(int h=0;h<3;h++)up+=min(rem[h],av[h]);
   dl+=w[i]*max(0,12-up);eg+=w[i]*min(up,12);
 }
 if(dl>18 || eg+12*(rem[0]+rem[1]+rem[2])<342)return;
 int i=ord[k],h=bl[i],lo=max(0,rem[h]-(room[h]-caps[i]));
 for(int t=lo;t<=caps[i];t++){
   w[i]+=t;rem[h]-=t;for(int c:inc[i])sl[c]-=t;
   for(int m=g[i];m;m&=m-1)d[__builtin_ctz(m)]+=t;
   dfs(k+1,e+t*d[i]);
   for(int m=g[i];m;m&=m-1)d[__builtin_ctz(m)]-=t;
   for(int c:inc[i])sl[c]+=t;rem[h]+=t;w[i]-=t;
 }
}
int main(){
 while(scanf("%d%d%d%d",&ci,&v,&a,&b)==4){
    for(int i=0;i<v;i++){if(scanf("%d",g+i)!=1)return 2;inc[i].clear();}
    if(scanf("%d",&nc)!=1||nc>2048)return 3;
    for(int h=0;h<nc;h++){if(scanf("%d",cl+h)!=1)return 4;for(int i=0;i<v;i++)if(cl[h]>>i&1)inc[i].push_back(h);}
    for(int da:{11,12})for(int db:{11,12}){
      sumroot=da+db;if(sumroot<23)continue;
      rem[0]=da;rem[1]=db;rem[2]=30-da-db;
      int base=0;bool ok=true;
      for(int i=0;i<v;i++){
       w[i]=1;d[i]=pc(g[i]);base+=d[i];ord[i]=i;
       bl[i]=(g[a]>>i&1)?0:(g[b]>>i&1)?1:2;--rem[bl[i]];
      }
      for(int h=0;h<nc;h++)if((sl[h]=12-pc(cl[h]))<0)ok=false;
      stable_sort(ord,ord+v,[&](int i,int j){if(bl[i]!=bl[j])return bl[i]>bl[j];return inc[i].size()>inc[j].size();});
      if(ok && *min_element(rem,rem+3)>=0)dfs(0,base/2);
    }
 }
 fprintf(stderr,"integer weight DFS nodes=%lld accepted rooted assignments=%lld\n",nodes,leaves);
}
'''
rows=[]
cliques=[]
for C in cores:
    cliques.append([sum(1<<i for i in c) for c in nx.find_cliques(nx.complement(C))])
for ci,a,b in sorted(roots):
    H=cores[ci];g=[sum(1<<j for j in H[i]) for i in H]
    rows.append((ci,len(g),a,b,*g,len(cliques[ci]),*cliques[ci]))

# Independent order obstruction: for any split with A to the left of B,
# let x,y be sizes of arbitrary subsets of the two parts. If x>=7,y>=6,
# avoiding AP13 requires >=(x-6)(y-5) red cross-edges. Strip innermost
# edges of columns, rows, ..., columns in the rectangle for 11 rounds:
# successive column capacities y,...,y-5; row capacities x-1,...,x-5.
# At each split enumerate right type subsets and optimize the left subset
# exactly. An order must follow a monotone path through admissible splits.
lattice=r'''
#include <algorithm>
#include <cstdio>
#include <vector>
using namespace std;
int main(){
 int v,id;
 while(scanf("%d%d",&id,&v)==2){
  int w[32],g[32],step[32],sz=1;
  for(int i=0;i<v;i++)if(scanf("%d",g+i)!=1)return 2;
  for(int i=0;i<v;i++){if(scanf("%d",w+i)!=1)return 3;step[i]=sz;sz*=w[i]+1;}
  vector<char> reachable(sz);reachable[0]=1;long long vis=0,cut=0;
  // Only right types with a common non-red left type need not be used:
  // enumerate all masks for small cores. Larger cores get biclique tests only.
  int V=1<<v;vector<int> compat(V),ys(V),red(V);
  for(int m=1;m<V;m++){int t=__builtin_ctz(m);compat[m]=(m==(m&-m)?V-1:compat[m&(m-1)])&~g[t];}
  for(int s=1;s<sz;s++){
   int R[32],L[32],cnt=0,rm=0;bool parent=false;
   for(int i=0;i<v;i++){
    R[i]=(s/step[i])%(w[i]+1);L[i]=w[i]-R[i];cnt+=R[i];
    if(R[i]){rm|=1<<i;parent|=reachable[s-step[i]];}
   }
   if(!parent)continue;++vis;
   if(cnt<6||cnt>23){reachable[s]=1;continue;}
   bool ok=true;
   // Descending submasks do not support increasing-order subset sums.
   // Gray order updates all red degrees and y in time proportional to degree.
   int types[32],k=0;for(int m=rm;m;m&=m-1)types[k++]=__builtin_ctz(m);
   int curr=0,y=0,d[32]={};
   for(int j=1;j<(1<<k);j++){
    int t=types[__builtin_ctz((unsigned)j)],bit=1<<t;
    curr^=bit;int add=(curr&bit)?R[t]:-R[t];y+=add;
    for(int z=g[t];z;z&=z-1)d[__builtin_ctz(z)]+=add;
    if(y<6)continue;
    int val=0;
    for(int i=0;i<v;i++)val+=L[i]*max(0,y-5-d[i]);
    if(val>6*(y-5)){ok=false;break;}
   }
   if(ok)reachable[s]=1;else ++cut;
  }
  printf("%d %d %d %lld %lld\n",id,(int)reachable.back(),sz,vis,cut);fflush(stdout);
 }
}
'''
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp)
    for name,src in (("w",source),("o",lattice)):
        (p/(name+".cc")).write_text(src)
        subprocess.run([shutil.which("g++") or "clang++","-O3","-mpopcnt","-std=c++17",
                        str(p/(name+".cc")),"-o",str(p/name)],check=True)
    res=subprocess.run([str(p/"w")],input="".join(" ".join(map(str,row))+"\n" for row in rows),
                       text=True,capture_output=True,check=True,timeout=140)
    print(res.stderr.strip(),flush=True)
    profiles=set()
    for line in res.stdout.splitlines():
        _,ci,*a=line.split();ci=int(ci);w=tuple(map(int,a))
        profiles.add((ci,min(tuple(w[i] for i in perm) for perm in autom[ci])))
    jobs=sorted(profiles)
    print("N=30 surviving core masks, profile counts and edge histograms",flush=True)
    for ci in sorted({ci for ci,w in jobs}):
        C=cores[ci]; ws=[w for c,w in jobs if c==ci]
        print(ci,[sum(1<<j for j in C[i]) for i in C],len(ws),
              sorted(Counter(sum(w[i]*w[j] for i,j in C.edges) for w in ws).items()),flush=True)
    # Profile a deterministic sample before deciding whether the rectangle
    # obstruction is worth integrating into the full order DFS.
    sample=[]
    for ci in sorted({ci for ci,w in jobs}, key=lambda ci:len(cores[ci])):
        ids=[j for j,(c,w) in enumerate(jobs) if c==ci]
        sample.extend(dict.fromkeys((ids[0],ids[len(ids)//2],ids[-1])))
    sample=sample[:10]
    for j in sample:
        ci,w=jobs[j];C=cores[ci]
        row=(j,len(w),*(sum(1<<b for b in C[a]) for a in C),*w)
        try:
            r=subprocess.run([str(p/"o")],input=" ".join(map(str,row))+"\n",
                             text=True,capture_output=True,check=True,timeout=6)
        except subprocess.TimeoutExpired:
            print("rectangle partial",ci,w,flush=True)
        else:
            print("rectangle (id,path,states,reached,cut)",ci,w,r.stdout.strip(),flush=True)
```
