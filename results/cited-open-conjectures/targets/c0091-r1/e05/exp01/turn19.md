```python
import itertools as I, tempfile, subprocess
from collections import Counter
from pathlib import Path
import numpy as np
from pysat.solvers import Solver

# Can the five-colour K5 planting always be repaired by splitting just one
# site's four terminals, leaving the other four sites monochromatic?
def canon(s):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in s)
def pats(s=()):
    if len(s)==8:
        yield s;return
    for a in range(min(4,max(s,default=-1)+2)):
        if len(s)<4 or a!=s[len(s)-4]:yield from pats(s+(a,))
P=list(pats());ix={p:i for i,p in enumerate(P)}
orders=list(I.permutations(range(4)))
mono=[p for p in P if len(set(p[:4]))==1 and len(set(p[4:]))==3]
split=[p for p in P if len(set(p[4:]))==4]
Q=mono+split
assert (len(mono),len(split))==(6,81)
qi={p:i for i,p in enumerate(Q)}
pm=np.array([[qi[canon(tuple(p[i] for i in r)+tuple(p[i+4] for i in r))] for p in Q] for r in orders])
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Edge=pair<int,int>;using EL=vector<Edge>;using Lab=array<int,12>;
struct Kernel{
 int n,adj[12][3],deg[12]={},mat[12][12]={};bool get;string best;vector<Lab> labels;
 Kernel(int n,const EL&E,bool get):n(n),get(get){
  for(auto [a,b]:E){adj[a][deg[a]++]=b;adj[b][deg[b]++]=a;mat[a][b]++;if(a!=b)mat[b][a]++;}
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
   string key;for(int a=0;a<n;a++)for(int b=a;b<n;b++)key.push_back(mat[p[a]][p[b]]);
   if(best.empty()||key<best){best=key;labels.clear();}
   if(get&&key==best)labels.push_back(p);
  }else{
   int cnt[12]={},h=-1;for(int v=0;v<n;v++)cnt[c[v]]++;
   for(int j=0;j<l;j++)if(cnt[j]>1&&(h<0||cnt[j]<cnt[h]))h=j;
   for(int i=0;i<n;i++)if(c[i]==h){
    Lab x=c;for(int v=0;v<n;v++)x[v]+=(x[v]>h||i==v);ir(x,l+1);
   }
  }
 }
};
vector<EL> grow(int n,const vector<EL>&layer){
 map<string,EL> out;
 auto add=[&](EL e){
  for(auto &p:e)if(p.first>p.second)swap(p.first,p.second);sort(e.begin(),e.end());
  Kernel k(n+2,e,false);out.try_emplace(k.best,move(e));
 };
 for(auto &e:layer)for(int i=0;i<int(e.size());i++){
  auto [a,b]=e[i];EL r=e;r.erase(r.begin()+i);
  auto insert=[&](initializer_list<Edge> q){auto v=r;v.insert(v.end(),q);add(move(v));};
  insert({{a,n},{n,b},{n,n+1},{n+1,n+1}});
  insert({{a,n},{n,n+1},{n,n+1},{n+1,b}});
  for(int j=i+1;j<int(e.size());j++){
   auto [c,d]=e[j];auto v=r;v.erase(v.begin()+j-1);
   v.insert(v.end(),{{a,n},{n,b},{c,n+1},{n+1,d},{n,n+1}});add(move(v));
  }
 }
 vector<EL> ans;for(auto &p:out)ans.push_back(move(p.second));return ans;
}
using B=array<unsigned char,11>;
B ex[868],row;int raw[65536],can[65536],where[868];
int n,g[16][3],deg[16],nf[16],ck[16][3][2],ne[16],ear[16][3],ord[16],col[16],kernel,s[18];
EL E,edges;vector<vector<int>> maps;bool seeded[868];
void add(int a,int b){assert(a!=b);g[a][deg[a]++]=b;g[b][deg[b]++]=a;edges.push_back({a,b});}
void prep(bool plant){
 int pos[16];fill(pos,pos+n,-1);fill(ne,ne+n,0);fill(nf,nf+n,0);
 for(int j=0;j<n;j++){
  int best=-1,score=-1;
  if(plant&&j<4)best=n-4+j;
  else for(int v=0;v<n;v++)if(pos[v]<0){
   int sc=0;for(int z=0;z<deg[v];z++){
    int u=g[v][z];sc+=5*(pos[u]>=0);if(deg[u]==3){int h=0;
     for(int k=0;k<3;k++)h+=pos[g[u][k]]>=0;sc+=h==2?7:h;}
   }
   if(sc>score){best=v;score=sc;}
  }
  ord[j]=best;pos[best]=j;
 }
 for(int v=0;v<n;v++){
  assert(deg[v]==3-(v>=n-4));
  for(int j=0;j<deg[v];j++)if(pos[g[v][j]]<pos[v])ear[v][ne[v]++]=g[v][j];
  if(deg[v]==3){int a[3];copy(g[v],g[v]+3,a);sort(a,a+3,[&](int x,int y){return pos[x]<pos[y];});
   int f=nf[a[2]]++;ck[a[2]][f][0]=a[0];ck[a[2]][f][1]=a[1];}
 }
}
bool match(const int*m,int i,int rem){
 if(i==4)return true;
 for(int k=m[i]&rem;k;k&=k-1)if(match(m,i+1,rem^(k&-k)))return true;
 return false;
}
template<bool plant>bool dfs(int d,int used){
 if(d==n){
  if(plant){
   int m[4];
   for(int j=0;j<4;j++){int t=n-4+j,a=col[g[t][0]],b=col[g[t][1]];
    assert(col[t]==0&&a!=0&&b!=0);m[j]=a==b?30^(1<<a):(1<<a)|(1<<b);}
   return match(m,0,30);
  }
  int own=0,ban=0;for(int j=n-4;j<n;j++){
   int a=col[g[j][0]],b=col[g[j][1]];own=4*own+col[j];ban=4*ban+(a==b?a:6-col[j]-a-b);}
  int h=raw[(own<<8)|ban];assert(h>=0);
  if(!seeded[h]){seeded[h]=true;for(int j=0;j<11;j++)row[j]|=ex[h][j];}
  return false;
 }
 int i=ord[d],m=plant&&d<4?1:(1<<min(plant?5:4,used+1))-1;
 for(int k=0;k<ne[i];k++)m&=~(1<<col[ear[i][k]]);
 for(int k=0;k<nf[i];k++){int a=col[ck[i][k][0]],b=col[ck[i][k][1]];
  m&=a==b?~(1<<a):(1<<a)|(1<<b);}
 while(m){int a=__builtin_ctz(m);m&=m-1;col[i]=a;if(dfs<plant>(d+1,max(a+1,used)))return true;}
 return false;
}
int all=0,planted=0;
void solve(){
 ++all;
 for(int v=n-4;v<n;v++)for(int j=0;j<2;j++)if(g[v][j]>=n-4)return;
 prep(true);if(!dfs<true>(0,0))return;++planted;
 prep(false);row.fill(0);fill(seeded,seeded+868,false);dfs<false>(0,0);
 putchar(n);for(auto [a,b]:edges)putchar(16*a+b);fwrite(row.data(),1,11,stdout);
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
 fill(where,where+868,-1);for(int i=0;i<87;i++){int j;assert(scanf("%d",&j)==1);where[j]=i;}
 for(int k=0;k<65536;k++){int h=0,m[4]={-1,-1,-1,-1},s=0;
  for(int j=14;j>=0;j-=2){int a=k>>j&3;if(m[a]<0)m[a]=s++;h=4*h+m[a];}raw[k]=can[h];}
 for(int h=0;h<868;h++){
  int own=0;for(int j=0;j<4;j++)own=4*own+P[h][j];
  for(int e=0;e<256;e++){
   bool ok=true;for(int j=0;j<4;j++){int a=e>>(6-2*j)&3;if(a==P[h][j]||a==P[h][4+j])ok=false;}
   if(ok){int p=where[raw[256*own+e]];if(p>=0)ex[h][p/8]|=1<<(p%8);}
  }
 }
 n=4;add(0,1);add(1,2);add(2,3);add(3,0);solve();
 vector<EL> layer={{{0,1},{0,1},{0,1}},{{0,0},{0,1},{1,1}}};
 for(kernel=2;kernel<=12;kernel+=2){
  all=planted=0;
  for(auto &q:layer){
   E=q;Kernel k(kernel,E,true);set<vector<int>> M;
   for(auto &l:k.labels){
    Lab p={};for(int j=0;j<kernel;j++)p[k.labels[0][j]]=l[j];
    vector<int> order;for(int j=0;j<int(E.size());j++){
     auto [a,b]=E[j];auto e=minmax(p[a],p[b]);Edge u={e.first,e.second};
     order.push_back((lower_bound(E.begin(),E.end(),u)-E.begin())+(j-(lower_bound(E.begin(),E.end(),E[j])-E.begin())));
    }
    M.insert(order);
   }
   maps.assign(M.begin(),M.end());subs(0,4);
  }
  fprintf(stderr,"order %d all %d planted %d\n",kernel+4,all,planted);fflush(stderr);
  if(kernel<12)layer=grow(kernel,layer);
 }
}
'''
inp='\n'.join(' '.join(map(str,p)) for p in P)+'\n'+' '.join(str(ix[p]) for p in Q)+'\n'
with tempfile.TemporaryDirectory() as d:
    w=Path(d);(w/'x.cpp').write_text(src)
    subprocess.run(['g++','-O3','-std=c++17',str(w/'x.cpp'),'-o',str(w/'x')],check=True)
    data=subprocess.run([str(w/'x')],input=inp.encode(),stdout=subprocess.PIPE,check=True).stdout
z=0;byrow={};counts=Counter()
while z<len(data):
    n=data[z];ne=(3*n-4)//2;E=data[z+1:z+1+ne];row=data[z+1+ne:z+12+ne];z+=12+ne
    byrow.setdefault(row,(n,E));counts[n]+=1
assert (counts[8],counts[10],counts[12])==(3,28,517)
minimal=[];source=[];seen=set()
for b in sorted(byrow,key=lambda b:int.from_bytes(b,'little').bit_count()):
    v=np.unpackbits(np.frombuffer(b,np.uint8),bitorder='little')[:87]
    orb={int.from_bytes(u,'little'):j for j,u in enumerate(np.packbits(v[pm],axis=1,bitorder='little'))}
    r=next(iter(orb))
    if r in seen:continue
    seen.update(orb)
    if any(m&r==m for m in minimal):continue
    minimal.extend(orb);source.extend((byrow[b],orders[j]) for j in orb.values())
print("plantable fragments",sum(counts.values()),"labelled/port choices",(24*sum(counts.values()))**5,
      "distinct ordered repair profiles",len(seen),"minimal",len(minimal),flush=True)

# Block every tuple repaired by each possible single split. Literal colours
# at the four monochromatic sites can be fixed in their vertex-label order.
patterns=set()
for s in range(5):
    other=[u for u in range(5) if u!=s];color={u:j for j,u in enumerate(other)}
    for t in I.product(*(set(range(4))-{j} for j in range(4))):
        def at(u,v):return t[color[v]] if u==s else color[u]
        r=[]
        for u in range(5):
            nb=[v for v in range(5) if v!=u]
            p=canon(tuple(at(u,v) for v in nb)+tuple(at(v,u) for v in nb))
            r.append(qi[p])
        patterns.add(tuple(r))
assert len(patterns)==405
D=lambda i,h:1+i*87+h
S=lambda i,k:1+5*87+i*len(minimal)+k
C=[[D(i,j) for i,j in enumerate(r)] for r in patterns]
for i in range(5):
    C.append([S(i,k) for k in range(len(minimal))])
    for k,m in enumerate(minimal):
        C.extend([-S(i,k),-D(i,h)] for h in range(87) if (m>>h)&1)
with Solver(name='g4',bootstrap_with=C) as s:
    sat=s.solve()
    print("tuple forbidding every single-site repair exists",sat,flush=True)
    if sat:
        model=set(s.get_model())
        chosen=[next(k for k in range(len(minimal)) if S(i,k) in model) for i in range(5)]
        assert all(any(not (minimal[k]>>r[i])&1 for i,k in enumerate(chosen)) for r in patterns)
        print("repair obstruction (order, edges, native port -> neighbour rank)",
              [(source[k][0][0],[divmod(x,16) for x in source[k][0][1]],source[k][1]) for k in chosen],
              flush=True)
        # Work out exactly how many sites must split in this assembled graph.
        import networkx as nx
        H=nx.Graph();T=[];off=0
        for u,k in enumerate(chosen):
            (n,E),r=source[k];nb=[v for v in range(5) if v!=u]
            H.add_nodes_from(range(off,off+n))
            H.add_edges_from((off+a,off+b) for a,b in (divmod(x,16) for x in E))
            T.append({nb[j]:off+n-4+r.index(j) for j in range(4)});off+=n
        for u,v in I.combinations(range(5),2):H.add_edge(T[u][v],T[v][u])
        assert nx.is_connected(H) and all(len(H[v])==3 for v in H)
        for q in (4,5):
            X=lambda u,a:1+q*u+a
            C=[];bad=[t for t in I.product(range(q),repeat=3) if len(set(t))!=2]
            for u in H:
                C.append([X(u,a) for a in range(q)])
                C.extend([-X(u,a),-X(u,b)] for a,b in I.combinations(range(q),2))
                C.extend([-X(v,a) for v,a in zip(H[u],t)] for t in bad)
            for u,v in H.edges():C.extend([-X(u,a),-X(v,a)] for a in range(q))
            flags=[1+q*len(H)+u for u in range(5)]
            for u,d in enumerate(T):
                L=list(d.values())
                for v in L[1:]:
                    C.extend([-flags[u],-X(L[0],a),X(v,a)] for a in range(q))
            with Solver(name='g4',bootstrap_with=C) as s:
                found=False
                for cut in range(6):
                    for a in I.combinations(flags,5-cut):
                        if s.solve(assumptions=list(a)):
                            model=set(s.get_model());found=True;break
                    if found:break
                assert found
                c=[next(a for a in range(q) if X(u,a) in model) for u in H]
                assert all(c[u]!=c[v] for u,v in H.edges()) and all(len({c[v] for v in H[u]})==2 for u in H)
                print("full graph palette",q,"minimum split",cut,"witness",''.join(map(str,c)),flush=True)

# Independent three-colour lower bound for the previously reported 50-vertex
# control: the ten-vertex open fragment alone already suffices if no leaf survives.
E=[(0,1),(0,6),(0,7),(1,2),(1,4),(2,3),(2,6),(3,8),(3,9),(4,5),(4,7),(5,8),(5,9)]
g=[[] for _ in range(10)]
for u,v in E:g[u].append(v);g[v].append(u)
c=[-1]*10;depth=[0]*11
def dfs(i,used):
    depth[i]+=1
    if i==10:return
    for a in range(min(3,used+1)):
        if any(c[v]==a for v in g[i]):continue
        c[i]=a
        if all(len(g[u])!=3 or any(c[v]<0 for v in g[u]) or len({c[v] for v in g[u]})==2 for u in g[i]):
            dfs(i+1,max(used,a+1))
        c[i]=-1
dfs(0,0)
print("sharp 50-vertex control: open three-colour survivors by depth",depth,flush=True)
```
