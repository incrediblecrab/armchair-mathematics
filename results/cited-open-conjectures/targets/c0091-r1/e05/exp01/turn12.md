```python
import itertools as I, math, subprocess, tempfile, time
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx
import numpy as np

def kernels():
    layer=[((0,1),)*3,((0,0),(0,1),(1,1))]
    for n in range(2,11,2):
        new=[]; buckets=defaultdict(list)
        def add(E):
            E=tuple(sorted(tuple(sorted(e)) for e in E)); G=nx.Graph()
            for e,m in Counter(E).items(): G.add_edge(*e,m=str(m))
            key=nx.weisfeiler_lehman_graph_hash(G,edge_attr='m')
            if any(nx.is_isomorphic(G,H,edge_match=lambda a,b:a['m']==b['m']) for H in buckets[key]):return
            buckets[key].append(G);new.append(E)
        for E in layer:
            B=sorted(set(E)); G=nx.Graph()
            for e,m in Counter(E).items():G.add_edge(*e,m=m)
            perms=set()
            for p in nx.algorithms.isomorphism.GraphMatcher(G,G,edge_match=lambda a,b:a['m']==b['m']).isomorphisms_iter():
                perms.add(tuple(E.index(tuple(sorted((p[a],p[b]))))+j-E.index((a,b))
                                for j,(a,b) in enumerate(E)))
            yield n,E,sorted(perms)
            if n==10:continue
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
def line(x):return ' '.join(map(str,x))
P=list(pats()); ix={p:i for i,p in enumerate(P)}
orders=list(I.permutations(range(4)))
perm=np.array([[ix[canon(tuple(p[i] for i in r)+tuple(p[i+4] for i in r))] for p in P] for r in orders])
spec=list(kernels())
print("kernel counts",sorted(Counter(n for n,_,_ in spec).items()),flush=True)
inp=[str(len(P)),*map(line,P),str(len(spec))]
for n,E,pp in spec:
    inp.append(line([n,len(E),len(pp),*(a for e in E for a in e)]))
    inp.extend(map(line,pp))
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
using B=array<unsigned char,109>;
int raw[65536],can[65536],n,np,col[16],g[16][3],deg[16],forbid[16][3][2],nf[16],early[16][3],ne[16];
B expansions[868],row; bool usedSeed[868];
int kernel,ke,E[16][2],sub[16],lenp;vector<vector<int>> maps;vector<pair<int,int>> edges;
void add(int a,int b){
 assert(a!=b&&deg[a]<3&&deg[b]<3);g[a][deg[a]++]=b;g[b][deg[b]++]=a;edges.push_back({a,b});
}
void dfs(int i,int used){
 if(i==n){
  int own=0,oth=0;
  for(int j=n-4;j<n;j++){
   int a=col[g[j][0]],b=col[g[j][1]];
   int ban=a==b?a:6-col[j]-a-b;
   own=4*own+col[j];oth=4*oth+ban;
  }
  int h=raw[(own<<8)|oth];assert(h>=0);
  if(!usedSeed[h]){usedSeed[h]=true;for(int j=0;j<109;j++)row[j]|=expansions[h][j];}
  return;
 }
 int m=(1<<min(4,used+1))-1;
 for(int k=0;k<ne[i];k++)m&=~(1<<col[early[i][k]]);
 for(int k=0;k<nf[i];k++){
  int a=col[forbid[i][k][0]],b=col[forbid[i][k][1]];
  m&=a==b?~(1<<a):(1<<a)|(1<<b);
 }
 while(m){int a=__builtin_ctz(m);m&=m-1;col[i]=a;dfs(i+1,max(a+1,used));}
}
void solve(){
 fill(ne,ne+n,0);fill(nf,nf+n,0);
 for(int v=0;v<n;v++){
  assert(deg[v]==3-(v>=n-4));
  for(int k=0;k<deg[v];k++)if(g[v][k]<v)early[v][ne[v]++]=g[v][k];
  if(deg[v]==3){int a[3];copy(g[v],g[v]+3,a);sort(a,a+3);
   int f=nf[a[2]]++;forbid[a[2]][f][0]=a[0];forbid[a[2]][f][1]=a[1];}
 }
 row.fill(0);fill(usedSeed,usedSeed+868,false);dfs(0,0);
 putchar(n);for(auto [a,b]:edges)putchar(16*a+b);fwrite(row.data(),1,109,stdout);
}
void enumsub(int i,int left){
 if(i==ke){
  if(left)return;
  for(auto &p:maps){int j=0;while(j<ke&&sub[p[j]]==sub[j])j++;if(j<ke&&sub[p[j]]<sub[j])return;}
  n=kernel+4;edges.clear();fill(deg,deg+n,0);int t=kernel;
  for(int j=0;j<ke;j++){
   int a=E[j][0];for(int d=0;d<sub[j];d++){add(a,t);a=t++;}add(a,E[j][1]);
  }
  assert(t==n);solve();return;
 }
 int lo=(E[i][0]==E[i][1])?2:0;
 if(i&&E[i][0]==E[i-1][0]&&E[i][1]==E[i-1][1])lo=max(lo,max(1,sub[i-1]));
 for(int j=lo;j<=left;j++){sub[i]=j;enumsub(i+1,left-j);}
}
int main(){
 assert(scanf("%d",&np)==1&&np==868);fill(can,can+65536,-1);
 vector<array<int,8>> P(np);
 for(int j=0;j<np;j++){int k=0;for(int &x:P[j]){assert(scanf("%d",&x)==1);k=4*k+x;}can[k]=j;}
 for(int k=0;k<65536;k++){int h=0,m[4]={-1,-1,-1,-1},s=0;
  for(int j=14;j>=0;j-=2){int a=k>>j&3;if(m[a]<0)m[a]=s++;h=4*h+m[a];}raw[k]=can[h];}
 for(int h=0;h<np;h++){
  int own=0;for(int j=0;j<4;j++)own=4*own+P[h][j];
  for(int e=0;e<256;e++){
   bool ok=true;for(int j=0;j<4;j++){int a=e>>(6-2*j)&3;if(a==P[h][j]||a==P[h][4+j])ok=false;}
   if(ok){int p=raw[256*own+e];assert(p>=0);expansions[h][p/8]|=1<<(p%8);}
  }
 }
 n=4;add(0,1);add(1,2);add(2,3);add(3,0);solve();
 int ns;assert(scanf("%d",&ns)==1);
 while(ns--){
  assert(scanf("%d%d%d",&kernel,&ke,&lenp)==3);
  for(int i=0;i<ke;i++)assert(scanf("%d%d",&E[i][0],&E[i][1])==2);
  maps.assign(lenp,vector<int>(ke));for(auto &p:maps)for(int &x:p)assert(scanf("%d",&x)==1);
  enumsub(0,4);
 }
}
'''
def compile_run(cpp,inp):
    with tempfile.TemporaryDirectory() as d:
        w=Path(d);(w/'x.cpp').write_text(cpp)
        subprocess.run(['g++','-std=c++17','-O3',str(w/'x.cpp'),'-o',str(w/'x')],check=True)
        return subprocess.run([str(w/'x')],input=inp,capture_output=True,check=True).stdout
d=compile_run(cpp,('\n'.join(inp)+'\n').encode()); z=0; F=[]; rows=[]
while z<len(d):
    n=d[z];ne=(3*n-4)//2;E=[divmod(a,16) for a in d[z+1:z+1+ne]]
    F.append((n,E));rows.append(d[z+1+ne:z+110+ne]);z+=110+ne
assert z==len(d)
T=np.unpackbits(np.frombuffer(b''.join(rows),np.uint8).reshape(-1,109),axis=1,bitorder='little')[:,:868]
print("fragment counts",sorted(Counter(n for n,E in F).items()),"four-empty",
      sorted(Counter(F[i][0] for i in np.flatnonzero(~T.any(1))).items()),flush=True)

# For an unbounded palette the open terminal always has a suitable external
# colour. Check properness plus exactly two neighbour colours at cubic vertices.
def unrestricted(n,E):
    adj=[[] for _ in range(n)]
    for a,b in E:adj[a].append(b);adj[b].append(a)
    c=[-1]*n;counts=[0]*(n+1)
    def dfs(i,used):
        counts[i]+=1
        if i==n:return c.copy()
        for a in range(used+1):
            if any(c[v]==a for v in adj[i]):continue
            c[i]=a
            if all(len(adj[u])!=3 or any(c[v]<0 for v in adj[u]) or len({c[v] for v in adj[u]})==2 for u in adj[i]):
                sol=dfs(i+1,max(used,a+1))
                if sol is not None:return sol
            c[i]=-1
    return dfs(0,0),counts
stats=Counter()
for i in np.flatnonzero(~T.any(1)):
    n,E=F[i];sol,counts=unrestricted(n,E); stats[n,sol is not None]+=1
    if sol is not None:print("unrestricted local exception",n,E,sol,flush=True)
    if n<=12:print("small empty",n,E,"survivors",counts,flush=True)
print("four-empty by (order, unrestricted-feasible)",sorted(stats.items()),flush=True)
t=time.monotonic();orbits={}; split=max(i for i,(n,_) in enumerate(F) if n<=12)+1
for i in np.argsort(T.sum(1),kind='stable'):
    if not T[i].any():continue
    orbit=sorted(set(x.tobytes() for x in np.packbits(T[i][perm],axis=1,bitorder='little')))
    k=orbit[0]
    if k not in orbits:orbits[k]=[int(i),int(T[i].sum()),orbit]
    elif i<split:orbits[k][0]=int(i)
print("distinct ordered nonempty relations",sum(len(v[2]) for v in orbits.values()),"orbit count",len(orbits),
      "packing seconds",round(time.monotonic()-t,2),flush=True)
reducer=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using Bits=array<uint64_t,14>;
bool sub(const Bits&a,const Bits&b){for(int j=0;j<14;j++)if(a[j]&~b[j])return false;return true;}
int main(){
 vector<Bits> old,all; int i,k,small;
 while(fread(&i,4,1,stdin)==1){
  assert(fread(&k,4,1,stdin)==1&&fread(&small,4,1,stdin)==1);
  vector<Bits>b(k);for(auto &r:b)assert(fread(r.data(),1,109,stdin)==109);
  int flags=0;
  if(small&&!any_of(old.begin(),old.end(),[&](const Bits&m){return sub(m,b[0]);})){
   flags|=1;old.insert(old.end(),b.begin(),b.end());}
  if(!any_of(all.begin(),all.end(),[&](const Bits&m){return sub(m,b[0]);})){
   flags|=2;all.insert(all.end(),b.begin(),b.end());}
  putchar(flags);
 }
}
'''
items=sorted(orbits.values(),key=lambda v:(v[1],v[2][0]))
def packet(it):
    i,s,orb=it
    return np.array([i,len(orb),int(i<split)],'<i4').tobytes()+b''.join(orb)
flags=compile_run(reducer,b''.join(map(packet,items)))
assert len(flags)==len(items)
for flag in (1,2):
    sel=[x for f,x in zip(flags,items) if f&flag]
    print("order bound",12 if flag==1 else 14,"minimal orbit types",len(sel),
          "minimal ordered",sum(len(o) for _,_,o in sel),"representative orders",
          sorted(Counter(F[i][0] for i,_,_ in sel).items()),flush=True)
    if flag==1:assert len(sel)==374 and sum(len(o) for _,_,o in sel)==6384
```
