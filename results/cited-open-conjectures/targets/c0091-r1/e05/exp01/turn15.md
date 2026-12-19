```python
import itertools as I, time, subprocess, tempfile
from pathlib import Path
from collections import Counter
import networkx as nx
import numpy as np

start=time.monotonic()
def pats(s=()):
    if len(s)==8:
        yield s;return
    for a in range(min(4,max(s,default=-1)+2)):
        if len(s)<4 or a!=s[len(s)-4]:yield from pats(s+(a,))
def canon(s):
    d={};return tuple(d.setdefault(x,len(d)) for x in s)
P=list(pats());ix={p:i for i,p in enumerate(P)};orders=list(I.permutations(range(4)))
perm=np.array([[ix[canon(tuple(p[i] for i in r)+tuple(p[i+4] for i in r))] for p in P] for r in orders])
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstring>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Edge=pair<int,int>;using EList=vector<Edge>;using Lab=array<int,12>;
struct Kernel{
 int n,ne;int adj[12][3],deg[12]={},mat[12][12]={};
 string best;vector<Lab> labels;bool get;
 Kernel(int n,const EList &E,bool get):n(n),ne(E.size()),get(get){
  for(auto [a,b]:E){adj[a][deg[a]++]=b;adj[b][deg[b]++]=a;mat[a][b]++;if(a!=b)mat[b][a]++;}
  for(int v=0;v<n;v++)assert(deg[v]==3);
  ir({},1);
 }
 void ir(Lab c,int l){
  while(l<n){
   array<pair<int,int>,12> rank;
   for(int v=0;v<n;v++){
    int a=c[adj[v][0]],b=c[adj[v][1]],d=c[adj[v][2]];
    if(a>b)swap(a,b);if(b>d)swap(b,d);if(a>b)swap(a,b);
    rank[v]={((c[v]*16+a)*16+b)*16+d,v};
   }
   sort(rank.begin(),rank.begin()+n);
   int top=-1,last=-1;for(int k=0;k<n;k++){auto [v,i]=rank[k];if(v!=last){last=v;top++;}c[i]=top;}
   if(top+1==l)break;l=top+1;
  }
  if(l==n){
   Lab p={};for(int v=0;v<n;v++)p[c[v]]=v;
   string key;key.reserve(n*(n+1)/2);
   for(int a=0;a<n;a++)for(int b=a;b<n;b++)key.push_back(mat[p[a]][p[b]]);
   if(best.empty()||key<best){best=key;labels.clear();}
   if(get&&key==best)labels.push_back(p);
  }else{
   int count[12]={},h=-1;for(int v=0;v<n;v++)count[c[v]]++;
   for(int j=0;j<l;j++)if(count[j]>1&&(h<0||count[j]<count[h]))h=j;
   for(int i=0;i<n;i++)if(c[i]==h){
    Lab x=c;for(int v=0;v<n;v++)x[v]+=(x[v]>h||i==v);ir(x,l+1);
   }
  }
 }
};
vector<EList> grow(int n,const vector<EList>&layer){
 map<string,EList> out;
 auto add=[&](EList E){
  for(auto &e:E)if(e.first>e.second)swap(e.first,e.second);sort(E.begin(),E.end());
  Kernel k(n+2,E,false);out.try_emplace(k.best,move(E));
 };
 for(auto &E:layer)for(int i=0;i<int(E.size());i++){
  auto [a,b]=E[i];EList r=E;r.erase(r.begin()+i);
  auto insert=[&](initializer_list<Edge> q){auto v=r;v.insert(v.end(),q);add(move(v));};
  insert({{a,n},{n,b},{n,n+1},{n+1,n+1}});
  insert({{a,n},{n,n+1},{n,n+1},{n+1,b}});
  for(int j=i+1;j<int(E.size());j++){
   auto [c,d]=E[j];auto v=r;v.erase(v.begin()+j-1);
   v.insert(v.end(),{{a,n},{n,b},{c,n+1},{n+1,d},{n,n+1}});add(move(v));
  }
 }
 vector<EList> result;for(auto &p:out)result.push_back(move(p.second));return result;
}
int raw[65536],can[65536],n,c[16],g[16][3],deg[16],ck[16][3][2],nf[16],ear[16][3],ne[16],ord[16];
using B=array<unsigned char,109>;
B ex[868],row;bool seeded[868];
int kernel,s[18];EList E,edges;vector<vector<int>> maps;
void add(int a,int b){
 assert(a!=b&&deg[a]<3&&deg[b]<3);g[a][deg[a]++]=b;g[b][deg[b]++]=a;edges.push_back({a,b});
}
template<bool unbounded> bool dfs(int depth,int used){
 if(depth==n){
  if(unbounded)return true;
  int own=0,ban=0;for(int j=n-4;j<n;j++){
   int a=c[g[j][0]],b=c[g[j][1]];own=4*own+c[j];ban=4*ban+(a==b?a:6-c[j]-a-b);}
  int h=raw[(own<<8)|ban];assert(h>=0);
  if(!seeded[h]){seeded[h]=true;for(int j=0;j<109;j++)row[j]|=ex[h][j];}
  return false;
 }
 int i=ord[depth],m=(1<<min(unbounded?n:4,used+1))-1;
 for(int k=0;k<ne[i];k++)m&=~(1<<c[ear[i][k]]);
 for(int k=0;k<nf[i];k++){int a=c[ck[i][k][0]],b=c[ck[i][k][1]];
  m&=a==b?~(1<<a):(1<<a)|(1<<b);}
 while(m){int a=__builtin_ctz(m);m&=m-1;c[i]=a;if(dfs<unbounded>(depth+1,max(a+1,used)))return true;}
 return false;
}
int graphs=0,empties=0;
void solve(){
 int pos[16];fill(pos,pos+n,-1);fill(ne,ne+n,0);fill(nf,nf+n,0);
 for(int j=0;j<n;j++){
  int best=-1,score=-1;
  for(int v=0;v<n;v++)if(pos[v]<0){
   int sc=0;for(int k=0;k<deg[v];k++){
    int u=g[v][k];sc+=5*(pos[u]>=0);if(deg[u]==3){
     int d=0;for(int h=0;h<3;h++)d+=pos[g[u][h]]>=0;sc+=d==2?7:d;}}
   if(sc>score){best=v;score=sc;}
  }
  ord[j]=best;pos[best]=j;
 }
 for(int v=0;v<n;v++){
  assert(deg[v]==3-(v>=n-4));
  for(int k=0;k<deg[v];k++)if(pos[g[v][k]]<pos[v])ear[v][ne[v]++]=g[v][k];
  if(deg[v]==3){int a[3];copy(g[v],g[v]+3,a);sort(a,a+3,[&](int x,int y){return pos[x]<pos[y];});
   int f=nf[a[2]]++;ck[a[2]][f][0]=a[0];ck[a[2]][f][1]=a[1];}
 }
 row.fill(0);fill(seeded,seeded+868,false);dfs<false>(0,0);
 bool empty=none_of(row.begin(),row.end(),[](int a){return a!=0;});empties+=empty;graphs++;
 putchar(n);putchar(empty&&dfs<true>(0,0));for(auto [a,b]:edges)putchar(16*a+b);
 fwrite(row.data(),1,109,stdout);
}
void subs(int i,int left){
 if(i==(int)E.size()){
  if(left)return;for(auto &p:maps){int j=0;while(j<i&&s[p[j]]==s[j])j++;if(j<i&&s[p[j]]<s[j])return;}
  n=kernel+4;edges.clear();fill(deg,deg+n,0);int v=kernel;
  for(int j=0;j<i;j++){auto [a,b]=E[j];for(int d=0;d<s[j];d++){add(a,v);a=v++;}add(a,b);}
  assert(v==n);solve();return;
 }
 int lo=(E[i].first==E[i].second)?2:0;if(i&&E[i]==E[i-1])lo=max(lo,max(1,s[i-1]));
 for(int j=lo;j<=left;j++){s[i]=j;subs(i+1,left-j);}
}
int main(){
 fill(can,can+65536,-1);array<int,8>P[868];
 for(int j=0;j<868;j++){int k=0;for(int &x:P[j]){assert(scanf("%d",&x)==1);k=4*k+x;}can[k]=j;}
 for(int k=0;k<65536;k++){int h=0,m[4]={-1,-1,-1,-1},s=0;
  for(int j=14;j>=0;j-=2){int a=k>>j&3;if(m[a]<0)m[a]=s++;h=4*h+m[a];}raw[k]=can[h];}
 for(int h=0;h<868;h++){
  int own=0;for(int j=0;j<4;j++)own=4*own+P[h][j];
  for(int e=0;e<256;e++){
   bool ok=true;for(int j=0;j<4;j++){int a=e>>(6-2*j)&3;if(a==P[h][j]||a==P[h][4+j])ok=false;}
   if(ok){int p=raw[256*own+e];assert(p>=0);ex[h][p/8]|=1<<(p%8);}
  }
 }
 n=4;add(0,1);add(1,2);add(2,3);add(3,0);solve();
 vector<EList> layer={{{0,1},{0,1},{0,1}},{{0,0},{0,1},{1,1}}};
 auto st=chrono::steady_clock::now();
 for(kernel=2;kernel<=12;kernel+=2){
  graphs=empties=0;
  for(auto &q:layer){
   E=q;Kernel k(kernel,E,true);set<vector<int>> M;
   for(auto &l:k.labels){
    Lab p={};for(int j=0;j<kernel;j++)p[k.labels[0][j]]=l[j];
    vector<int> order;for(int j=0;j<int(E.size());j++){
     auto [a,b]=E[j];auto e=minmax(p[a],p[b]);Edge s={e.first,e.second};
     order.push_back((lower_bound(E.begin(),E.end(),s)-E.begin())+(j-(lower_bound(E.begin(),E.end(),E[j])-E.begin())));
    }
    M.insert(order);
   }
   maps.assign(M.begin(),M.end());subs(0,4);
  }
  fprintf(stderr,"order %d kernels %zu fragments %d four-empty %d seconds %.2f\n",kernel+4,layer.size(),graphs,empties,
   chrono::duration<double>(chrono::steady_clock::now()-st).count());fflush(stderr);
  if(kernel<12)layer=grow(kernel,layer);
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    w=Path(d);(w/'x.cpp').write_text(src)
    subprocess.run(['g++','-O3','-std=c++17',str(w/'x.cpp'),'-o',str(w/'x')],check=True)
    data=subprocess.run([str(w/'x')],input=('\n'.join(' '.join(map(str,p)) for p in P)+'\n').encode(),
                        stdout=subprocess.PIPE,check=True).stdout
print("census seconds",round(time.monotonic()-start,2),flush=True)
rows=[]; edges=[]; ns=[];z=0;empty=Counter(); gap=[]
while z<len(data):
    n,k=data[z:z+2];ne=(3*n-4)//2;z+=2
    edges.append(data[z:z+ne]);ns.append(n);m=data[z+ne:z+ne+109];rows.append(m);z+=ne+109
    if not any(m):empty[n]+=1
    if k:gap.append(len(rows)-1)
del data
def g6(i):
    g=nx.Graph();g.add_nodes_from(range(ns[i]));g.add_edges_from(divmod(x,16) for x in edges[i])
    return nx.to_graph6_bytes(g,header=False).decode().strip()
print("empty",sorted(empty.items()),"unrestricted-feasible among empty",[g6(i) for i in gap],flush=True)

# Deduplicate base orientations before testing domination. Containment in
# a port-permutation-closed pool is invariant under reordering the new table.
byrow={}
for i,m in enumerate(rows):
    if any(m):byrow.setdefault(m,i)
old=[];oldbase=[];new=[];newbase=[]
size=lambda x:int.from_bytes(x,'little').bit_count()
def orbit(m):
    a=np.unpackbits(np.frombuffer(m,np.uint8),bitorder='little')[:868]
    return set(int.from_bytes(b,'little') for b in np.packbits(a[perm],axis=1,bitorder='little'))
for b,i in sorted(byrow.items(),key=lambda z:size(z[0])):
    if ns[i]==16:continue
    m=int.from_bytes(b,'little')
    if not any((h&m)==h for h in old):
        old.extend(orbit(b));oldbase.append((m,i))
assert len(old)==7050 and len(oldbase)==414
small=sorted(old,key=int.bit_count)
for b,i in sorted(byrow.items(),key=lambda z:size(z[0])):
    if ns[i]!=16:continue
    m=int.from_bytes(b,'little')
    if any((h&m)==h for h in small) or any((h&m)==h for h in new):continue
    new.extend(orbit(b));newbase.append((m,i))
removed=[(m,i) for m,i in oldbase if any((h&m)==h for h in new)]
mbase=[(m,i) for m,i in oldbase if (m,i) not in removed]+newbase
print("new minimal orbit types",len(newbase),"ordered",len(new),"old orbit types removed",len(removed),
      "total minimal types",len(mbase),"total minimal ordered",sum(len(orbit(rows[i])) for m,i in mbase),flush=True)
print("new minimal graph6, ports last four",[g6(i) for m,i in newbase],flush=True)
print("total elapsed",round(time.monotonic()-start,2),flush=True)
```
