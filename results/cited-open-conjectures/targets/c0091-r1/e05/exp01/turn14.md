```python
import itertools as I, subprocess, tempfile, time
from pathlib import Path
from collections import Counter, defaultdict
import networkx as nx
import numpy as np

def line(x):return ' '.join(map(str,x))
def run(src,inp):
    with tempfile.TemporaryDirectory() as d:
        w=Path(d);(w/'x.cpp').write_text(src)
        subprocess.run(['g++','-O3','-std=c++17',str(w/'x.cpp'),'-o',str(w/'x')],check=True)
        return subprocess.run([str(w/'x')],input=inp,capture_output=True,check=True).stdout
def patterns(t,s=()):
    if len(s)==2*t:
        yield s;return
    for a in range(min(4,max(s,default=-1)+2)):
        if len(s)<t or a!=s[len(s)-t]:yield from patterns(t,s+(a,))
def canon(s):
    d={};return tuple(d.setdefault(x,len(d)) for x in s)
def kernels():
    layer=[((0,1),)*3,((0,0),(0,1),(1,1))]
    for n in range(2,11,2):
        new=[];buckets=defaultdict(list)
        def add(E):
            E=tuple(sorted(tuple(sorted(e)) for e in E));G=nx.Graph()
            for e,m in Counter(E).items():G.add_edge(*e,m=str(m))
            k=nx.weisfeiler_lehman_graph_hash(G,edge_attr='m')
            if any(nx.is_isomorphic(G,H,edge_match=lambda a,b:a['m']==b['m']) for H in buckets[k]):return
            new.append(E);buckets[k].append(G)
        for E in layer:
            G=nx.Graph()
            for e,m in Counter(E).items():G.add_edge(*e,m=m)
            pp={tuple(E.index(tuple(sorted((p[a],p[b]))))+j-E.index((a,b)) for j,(a,b) in enumerate(E))
                for p in nx.algorithms.isomorphism.GraphMatcher(
                G,G,edge_match=lambda a,b:a['m']==b['m']).isomorphisms_iter()}
            yield n,E,pp
            if n==10:continue
            for i,(a,b) in enumerate(E):
                R=E[:i]+E[i+1:]
                add(R+((a,n),(n,b),(n,n+1),(n+1,n+1)))
                add(R+((a,n),(n,n+1),(n,n+1),(n+1,b)))
                for j in range(i+1,len(E)):
                    c,d=E[j]
                    add(E[:i]+E[i+1:j]+E[j+1:]+((a,n),(n,b),(c,n+1),(n+1,d),(n,n+1)))
        layer=new

P={t:list(patterns(t)) for t in (2,4)};orders=list(I.permutations(range(4)))
K=list(kernels());inp=[]
for t in (2,4):
    inp += [line([t,len(P[t])]),*map(line,P[t]),str(len(K))]
    for n,E,pp in K:inp.extend([line([n,len(E),len(pp),*(a for e in E for a in e)]),*map(line,pp)])
local=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
using B=array<unsigned char,109>;
int raw[65536],can[65536],n,np,t,c[16],g[16][3],deg[16],checkv[16][3][2],nf[16],early[16][3],ne[16];
B expandm[868],row; bool usedSeed[868];
int kernel,ke,E[16][2],s[16];vector<vector<int>> maps;vector<pair<int,int>> edges;
void add(int a,int b){
 assert(a!=b&&deg[a]<3&&deg[b]<3);g[a][deg[a]++]=b;g[b][deg[b]++]=a;edges.push_back({a,b});
}
void dfs(int i,int used){
 if(i==n){
  int own=0,oth=0;
  for(int j=n-t;j<n;j++){
   int a=c[g[j][0]],b=c[g[j][1]],ban=a==b?a:6-c[j]-a-b;
   own=4*own+c[j];oth=4*oth+ban;
  }
  int h=raw[(own<<(2*t))|oth];assert(h>=0);
  if(!usedSeed[h]){usedSeed[h]=true;for(int j=0;j<(np+7)/8;j++)row[j]|=expandm[h][j];}
  return;
 }
 int m=(1<<min(4,used+1))-1;
 for(int k=0;k<ne[i];k++)m&=~(1<<c[early[i][k]]);
 for(int k=0;k<nf[i];k++){int a=c[checkv[i][k][0]],b=c[checkv[i][k][1]];
  m&=a==b?~(1<<a):(1<<a)|(1<<b);}
 while(m){int a=__builtin_ctz(m);m&=m-1;c[i]=a;dfs(i+1,max(a+1,used));}
}
void solve(){
 fill(ne,ne+n,0);fill(nf,nf+n,0);
 for(int v=0;v<n;v++){
  assert(deg[v]==3-(v>=n-t));
  for(int k=0;k<deg[v];k++)if(g[v][k]<v)early[v][ne[v]++]=g[v][k];
  if(deg[v]==3){int a[3];copy(g[v],g[v]+3,a);sort(a,a+3);
   int f=nf[a[2]]++;checkv[a[2]][f][0]=a[0];checkv[a[2]][f][1]=a[1];}
 }
 row.fill(0);fill(usedSeed,usedSeed+np,false);dfs(0,0);
 putchar(t);putchar(n);for(auto [a,b]:edges)putchar(16*a+b);fwrite(row.data(),1,(np+7)/8,stdout);
}
void subs(int i,int left){
 if(i==ke){
  if(left)return;
  for(auto &p:maps){int j=0;while(j<ke&&s[p[j]]==s[j])j++;if(j<ke&&s[p[j]]<s[j])return;}
  n=kernel+t;edges.clear();fill(deg,deg+n,0);int v=kernel;
  for(int j=0;j<ke;j++){int a=E[j][0];for(int d=0;d<s[j];d++){add(a,v);a=v++;}add(a,E[j][1]);}
  assert(v==n);solve();return;
 }
 int lo=(E[i][0]==E[i][1])?2:0;
 if(i&&E[i][0]==E[i-1][0]&&E[i][1]==E[i-1][1])lo=max(lo,max(1,s[i-1]));
 for(int j=lo;j<=left;j++){s[i]=j;subs(i+1,left-j);}
}
int main(){
 while(scanf("%d%d",&t,&np)==2){
 int M=1<<(2*t);
 fill(can,can+M*M,-1);vector<array<int,8>> P(np);
 for(int j=0;j<np;j++){int k=0;for(int i=0;i<2*t;i++){int &x=P[j][i];assert(scanf("%d",&x)==1);k=4*k+x;}can[k]=j;}
 for(int k=0;k<M*M;k++){int h=0,m[4]={-1,-1,-1,-1},s=0;
  for(int j=4*t-2;j>=0;j-=2){int a=k>>j&3;if(m[a]<0)m[a]=s++;h=4*h+m[a];}raw[k]=can[h];}
 for(int h=0;h<np;h++){
  expandm[h].fill(0);int own=0;for(int j=0;j<t;j++)own=4*own+P[h][j];
  for(int e=0;e<M;e++){
   bool ok=true;for(int j=0;j<t;j++){int a=e>>(2*(t-1-j))&3;if(a==P[h][j]||a==P[h][t+j])ok=false;}
   if(ok){int p=raw[M*own+e];assert(p>=0);expandm[h][p/8]|=1<<(p%8);}
  }
 }
 if(t==4){n=4;edges.clear();fill(deg,deg+n,0);add(0,1);add(1,2);add(2,3);add(3,0);solve();}
 int ns;assert(scanf("%d",&ns)==1);
 while(ns--){
  int l;assert(scanf("%d%d%d",&kernel,&ke,&l)==3);
  for(int i=0;i<ke;i++)assert(scanf("%d%d",&E[i][0],&E[i][1])==2);
  maps.assign(l,vector<int>(ke));for(auto &p:maps)for(int &x:p)assert(scanf("%d",&x)==1);
  subs(0,t);
 }}
}
'''
data=run(local,('\n'.join(inp)+'\n').encode()); z=0;F=defaultdict(list); raw=defaultdict(list)
while z<len(data):
    t,n=data[z:z+2];ne=(3*n-t)//2;nb=(len(P[t])+7)//8;z+=2
    F[t].append((n,data[z:z+ne]));raw[t].append(data[z+ne:z+ne+nb]);z+=ne+nb
assert z==len(data)
def g6(t,i):
    n,E=F[t][i];G=nx.Graph();G.add_nodes_from(range(n));G.add_edges_from(divmod(x,16) for x in E)
    return nx.to_graph6_bytes(G,header=False).decode().strip()
def bits(row):return int.from_bytes(np.packbits(row,bitorder='little'),'little')
def bytearray_to_rows(bs,n):
    return np.unpackbits(np.frombuffer(b''.join(bs),np.uint8).reshape(len(bs),-1),axis=1,bitorder='little')[:,:n]
def entries(k):
    while k:
        v=k&-k;k-=v;yield v.bit_length()-1
def order_perm(t):
    ix={p:i for i,p in enumerate(P[t])}
    return np.array([[ix[canon(tuple(p[i] for i in r)+tuple(p[i+t] for i in r))] for p in P[t]]
                     for r in I.permutations(range(t))])
def minimize(t):
    T=bytearray_to_rows(raw[t],len(P[t]));pm=order_perm(t);out=[];seen=set();orig=[]
    for i in np.argsort(T.sum(1),kind='stable'):
        if not T[i].any():continue
        sphere={bits(r):j for j,r in enumerate(T[i][pm])};r=next(iter(sphere))
        if r in seen:continue
        seen.update(sphere)
        if not any((m&r)==m for m in out):
            out.extend(sphere);orig.extend((int(i),j) for j in sphere.values())
    return out,orig,seen
D,O,DS=minimize(2);M,O4,MS=minimize(4)
print("two-port census",sorted(Counter(n for n,_ in F[2]).items()),"distinct nonempty",len(DS),
      "minimal ordered",[(g6(2,i),j,[P[2][b] for b in entries(k)]) for (i,j),k in zip(O,D)],flush=True)
assert len(M)==7050 and len(MS)==212484
ix={p:i for i,p in enumerate(P[4])}
def rung(p):
    u,v=p[:2];x,y=p[4:6]
    if x==y:return
    for a,b in I.product(range(4),repeat=2):
        if a!=x and b!=y and len({u,y,a})==len({v,x,b})==2:
            yield ix[canon((x,y)+p[2:4]+(a,b)+p[6:])]
def serial(p,k):
    for y,b in I.permutations(range(4),2):
        # The gadget's first terminal is the former external colour,
        # and its first external colour is the old terminal.
        if (k>>P[2].index(canon((p[4],y,p[0],b))))&1:
            yield ix[canon((y,)+p[1:4]+(b,)+p[5:])]
ops=[[sum(1<<h for h in set(rung(p))) for p in P[4]]]
for k in D:ops.append([sum(1<<h for h in set(serial(p,k))) for p in P[4]])
def make_lookup(op):
    T=[]
    for j in range(0,868,8):
        A=[0]
        for x in op[j:j+8]:A.extend([u|x for u in A])
        T.append(A)
    return T
def image(m,t):
    y=0
    for a,b in zip(m.to_bytes(109,'little'),t):y|=b[a]
    return y
# Check the algebraic rung transform directly on the square.
n,E=F[4][0];g=nx.Graph();g.add_nodes_from(range(6));g.add_edges_from(divmod(x,16) for x in E)
g.add_edges_from([(4,5),(0,4),(1,5)])
r=[4,5,2,3]
check=set()
for v in I.product(range(4),repeat=6):
    if any(v[a]==v[b] for a,b in g.edges()):continue
    if any(len({v[w] for w in g[u]})!=2 for u in (0,1)):continue
    C=[[a for a in range(4) if a!=v[u] and len({a,*[v[w] for w in g[u]]})==2] for u in r]
    for e in I.product(*C):check.add(ix[canon(tuple(v[u] for u in r)+e)])
lookups=list(map(make_lookup,ops))
assert set(entries(image(int.from_bytes(raw[4][0],'little'),lookups[0])))==check
pm=order_perm(4);base=sorted(M,key=int.bit_count);pool=base.copy();batch=base.copy()
stage=0;records=[];total=0
while batch and stage<6:
    exceptions=set();stats=[];witness={}
    for j,op in enumerate(lookups):
        vals={}
        for m in batch:vals.setdefault(image(m,op),m)
        incompatible=0
        for y,m in vals.items():
            if not any(h&y==h for h in pool):
                exceptions.add(y);incompatible+=1;witness[y]=(m,j)
        stats.append((j,len(vals),incompatible))
    total+=len(batch)*len(ops)
    print("stage",stage,"input states",len(batch),"distinct images and uncovered by operation",stats,flush=True)
    if not exceptions:break
    if 0 in exceptions:
        m,j=witness[0]
        print("empty image",j,"parent initial representative",
              (g6(4,O4[M.index(m)][0]),O4[M.index(m)][1]) if m in M else "derived",flush=True)
        break
    fresh=[];done=set()
    for y in sorted(exceptions,key=lambda m:(m.bit_count(),m)):
        if y in done:continue
        v=bytearray_to_rows([y.to_bytes(109,'little')],868)[0]
        orb={bits(r) for r in v[pm]};done.update(orb)
        if any((h&y)==h for h in fresh):continue
        fresh.extend(orb)
        if len(records)<20:
            m,j=witness[y];records.append((stage,j,y.bit_count(),g6(4,O4[M.index(m)][0]) if m in M else 'derived'))
    pool+=fresh;batch=fresh;stage+=1
print("total directed extension checks",total,"pool",len(pool),"small new examples",records,flush=True)
```
