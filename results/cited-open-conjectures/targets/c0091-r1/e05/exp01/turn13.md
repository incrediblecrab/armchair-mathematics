```python
import itertools as I, math, shutil, subprocess, tempfile, time
from pathlib import Path
from collections import Counter, defaultdict
import networkx as nx
import numpy as np

start=time.monotonic()
print("optional census tools", {k:shutil.which(k) for k in ("geng","nauty-geng","multig","nauty-multig")},flush=True)
def line(x):return ' '.join(map(str,x))
def run(src,data):
    with tempfile.TemporaryDirectory() as d:
        w=Path(d);(w/'x.cpp').write_text(src)
        subprocess.run(['g++','-O3','-std=c++17',str(w/'x.cpp'),'-o',str(w/'x')],check=True)
        return subprocess.run([str(w/'x')],input=data,capture_output=True,check=True).stdout
def patterns(s=()):
    if len(s)==8:
        yield s;return
    for a in range(min(4,max(s,default=-1)+2)):
        if len(s)<4 or a!=s[len(s)-4]:yield from patterns(s+(a,))
def canon(s):
    d={};return tuple(d.setdefault(x,len(d)) for x in s)
P=list(patterns());ix={p:i for i,p in enumerate(P)};orders=list(I.permutations(range(4)))
perm=np.array([[ix[canon(tuple(p[i] for i in r)+tuple(p[i+4] for i in r))] for p in P] for r in orders])
def kernels():
    layer=[((0,1),)*3,((0,0),(0,1),(1,1))]
    for n in range(2,11,2):
        new=[]; buckets=defaultdict(list)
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

K=list(kernels())
inp=[str(len(P)),*map(line,P),str(len(K))]
for n,E,pp in K:inp.extend([line([n,len(E),len(pp),*(a for e in E for a in e)]),*map(line,pp)])
local=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
using B=array<unsigned char,109>;
int raw[65536],can[65536],n,np,c[16],g[16][3],deg[16],checkv[16][3][2],nf[16],early[16][3],ne[16];
B expandm[868],row; bool usedSeed[868];
int kernel,ke,E[16][2],s[16];vector<vector<int>> maps;vector<pair<int,int>> edges;
void add(int a,int b){
 assert(a!=b&&deg[a]<3&&deg[b]<3);g[a][deg[a]++]=b;g[b][deg[b]++]=a;edges.push_back({a,b});
}
void dfs(int i,int used){
 if(i==n){
  int own=0,oth=0;
  for(int j=n-4;j<n;j++){
   int a=c[g[j][0]],b=c[g[j][1]],ban=a==b?a:6-c[j]-a-b;
   own=4*own+c[j];oth=4*oth+ban;
  }
  int h=raw[(own<<8)|oth];assert(h>=0);
  if(!usedSeed[h]){usedSeed[h]=true;for(int j=0;j<109;j++)row[j]|=expandm[h][j];}
  return;
 }
 int m=(1<<min(4,used+1))-1;
 for(int k=0;k<ne[i];k++)m&=~(1<<c[early[i][k]]);
 for(int k=0;k<nf[i];k++){
  int a=c[checkv[i][k][0]],b=c[checkv[i][k][1]];
  m&=a==b?~(1<<a):(1<<a)|(1<<b);
 }
 while(m){int a=__builtin_ctz(m);m&=m-1;c[i]=a;dfs(i+1,max(a+1,used));}
}
void solve(){
 fill(ne,ne+n,0);fill(nf,nf+n,0);
 for(int v=0;v<n;v++){
  assert(deg[v]==3-(v>=n-4));
  for(int k=0;k<deg[v];k++)if(g[v][k]<v)early[v][ne[v]++]=g[v][k];
  if(deg[v]==3){int a[3];copy(g[v],g[v]+3,a);sort(a,a+3);
   int f=nf[a[2]]++;checkv[a[2]][f][0]=a[0];checkv[a[2]][f][1]=a[1];}
 }
 row.fill(0);fill(usedSeed,usedSeed+868,false);dfs(0,0);
 putchar(n);for(auto [a,b]:edges)putchar(16*a+b);fwrite(row.data(),1,109,stdout);
}
void subs(int i,int left){
 if(i==ke){
  if(left)return;
  for(auto &p:maps){int j=0;while(j<ke&&s[p[j]]==s[j])j++;if(j<ke&&s[p[j]]<s[j])return;}
  n=kernel+4;edges.clear();fill(deg,deg+n,0);int t=kernel;
  for(int j=0;j<ke;j++){int a=E[j][0];for(int d=0;d<s[j];d++){add(a,t);a=t++;}add(a,E[j][1]);}
  assert(t==n);solve();return;
 }
 int lo=(E[i][0]==E[i][1])?2:0;
 if(i&&E[i][0]==E[i-1][0]&&E[i][1]==E[i-1][1])lo=max(lo,max(1,s[i-1]));
 for(int j=lo;j<=left;j++){s[i]=j;subs(i+1,left-j);}
}
int main(){
 assert(scanf("%d",&np)==1&&np==868);fill(can,can+65536,-1);vector<array<int,8>> P(np);
 for(int j=0;j<np;j++){int k=0;for(int &x:P[j]){assert(scanf("%d",&x)==1);k=4*k+x;}can[k]=j;}
 for(int k=0;k<65536;k++){int h=0,m[4]={-1,-1,-1,-1},s=0;
  for(int j=14;j>=0;j-=2){int a=k>>j&3;if(m[a]<0)m[a]=s++;h=4*h+m[a];}raw[k]=can[h];}
 for(int h=0;h<np;h++){
  int own=0;for(int j=0;j<4;j++)own=4*own+P[h][j];
  for(int e=0;e<256;e++){
   bool ok=true;for(int j=0;j<4;j++){int a=e>>(6-2*j)&3;if(a==P[h][j]||a==P[h][4+j])ok=false;}
   if(ok){int p=raw[256*own+e];assert(p>=0);expandm[h][p/8]|=1<<(p%8);}
  }
 }
 n=4;add(0,1);add(1,2);add(2,3);add(3,0);solve();
 int ns;assert(scanf("%d",&ns)==1);
 while(ns--){
  int l;assert(scanf("%d%d%d",&kernel,&ke,&l)==3);
  for(int i=0;i<ke;i++)assert(scanf("%d%d",&E[i][0],&E[i][1])==2);
  maps.assign(l,vector<int>(ke));for(auto &p:maps)for(int &x:p)assert(scanf("%d",&x)==1);
  subs(0,4);
 }
}
'''
d=run(local,('\n'.join(inp)+'\n').encode()); z=0;F=[];rows=[]
while z<len(d):
    n=d[z];ne=(3*n-4)//2;F.append((n,d[z+1:z+1+ne]));rows.append(d[z+1+ne:z+110+ne]);z+=110+ne
assert z==len(d)
T=np.unpackbits(np.frombuffer(b''.join(rows),np.uint8).reshape(-1,109),axis=1,bitorder='little')[:,:868]
square=[all(p[i]!=p[(i+1)%4] and len({p[(i-1)%4],p[(i+1)%4],p[i+4]})==2 for i in range(4)) for p in P]
assert np.array_equal(T[0],square)
def g6(i):
    n,E=F[i];G=nx.Graph();G.add_nodes_from(range(n));G.add_edges_from(divmod(x,16) for x in E)
    return nx.to_graph6_bytes(G,header=False).decode().strip()
minimum=[];origin=[];seen=set();reps=[]
for i in np.argsort(T.sum(1),kind='stable'):
    if not T[i].any():continue
    orbit={int.from_bytes(b,'little'):j for j,b in enumerate(np.packbits(T[i][perm],axis=1,bitorder='little'))}
    r=next(iter(orbit))
    if r in seen:continue
    seen.update(orbit)
    if any((m&r)==m for m in minimum):continue
    minimum.extend(orbit);origin.extend((int(i),j) for j in orbit.values());reps.append(int(i))
assert len(minimum)==7050 and len(seen)==212484 and len(reps)==414
print("additional minimal graph6 at order 14", [g6(i) for i in reps if F[i][0]==14],flush=True)

V=np.unpackbits(np.frombuffer(b''.join(m.to_bytes(109,'little') for m in minimum),np.uint8).reshape(-1,109),
                axis=1,bitorder='little')[:,:868].copy()
nodes=[];leaves={}
def tree(sel):
    h=len(nodes);ids=np.flatnonzero(V[sel].all(0));children=[]
    nodes.append((len(sel),ids,children))
    if len(sel)==1:leaves[h]=int(sel[0]);return h
    target=next(k for k in (8,22,50,100,190,340,560,869) if k>len(ids))
    rem=sel
    while len(rem):
        sub=rem
        while len(sub)>1:
            count=V[sub].sum(0);fixed=count==len(sub)
            if np.count_nonzero(fixed)>=target:break
            count[fixed]=0;p=count.argmax();assert count[p]
            sub=sub[V[sub,p]!=0]
        children.append(tree(sub));rem=np.setdiff1d(rem,sub,assume_unique=True)
    return h
tree(np.arange(len(V)))
pairs=list(I.permutations(range(4),2));inv=[pairs.index(e[::-1]) for e in pairs]
def word(p,f):return tuple(pairs.index((f[p[i]],f[p[4+i]])) for i in range(4))
di={word(p,f):j for j,p in enumerate(P) for f in orders}
words=[di[r] for r in I.product(range(12),repeat=4)]
norm=[sum(a*12**(3-i) for i,a in enumerate(word(p,range(4)))) for p in P]
inp=[line(words),line(norm),line(inv),str(len(nodes))]
for w,ids,ch in nodes:inp.append(line([w,len(ids),len(ch),*ids,*ch]))
print("tree nodes",len(nodes),"root classes",len(nodes[0][2]),"preparation seconds",round(time.monotonic()-start,2),flush=True)
join=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstring>
#include <vector>
using namespace std;
using U=unsigned long long;using Ar=array<int,3>;
struct B{
 U a[14]={};
 void set(int p){a[p/64]|=1ull<<(p%64);}
 bool hit(const B&o)const{for(int j=0;j<14;j++)if(a[j]&o.a[j])return true;return false;}
 void add(const B&o){for(int j=0;j<14;j++)a[j]|=o.a[j];}
};
struct Node{int wt;vector<int> p,ch;B m;};
vector<Node> N;int id[20736],norma[868],inv[12];vector<int> lit[868];
struct Projection{vector<int> a;vector<unsigned short>b[12],c[144];};
B R[868];int misses[2];
int avoid(int h,const B &reach){
 if(N[h].m.hit(reach))return -1;
 if(N[h].ch.empty())return h;
 for(int c:N[h].ch){int k=avoid(c,reach);if(k>=0)return k;}return -1;
}
bool rectangle(int h){
 B reach;for(int j:N[h].p)reach.add(R[j]);int k=avoid(0,reach);
 if(k<0)return true;
 if(N[h].ch.empty()){misses[0]=h;misses[1]=k;return false;}
 B possible;for(int j=0;j<868;j++)if(R[j].hit(N[k].m))possible.set(j);
 int u=avoid(h,possible);if(u>=0){misses[0]=u;misses[1]=k;return false;}
 for(int c:N[h].ch)if(!rectangle(c))return false;
 return true;
}
void proj(Projection &t,int h,int role,int cap){
 auto &p=N[h].p;int n=p.size(),l=min(n,cap);
 for(int i=0;i<l;i++){int j=p[i*n/l];
  if(role==0){t.a.push_back(norma[j]);continue;}
  for(int r:lit[j]){if(role==1)t.b[r/144%12].push_back(r);else t.c[r/144].push_back(r);}
 }
}
bool certify(Ar t,int cap){
 Projection A,B0,C;proj(A,t[0],0,cap);proj(B0,t[1],1,cap);proj(C,t[2],2,cap);memset(R,0,sizeof(R));
 for(int a:A.a){
  int ab=inv[a/1728],ac=inv[a/144%12],ad=inv[a/12%12],ae=inv[a%12];
  for(int b:B0.b[ab]){
   int bc=inv[b/1728],bd=inv[b/12%12],be=inv[b%12];
   int d=(144*ad+12*bd)*12,e=(144*ae+12*be)*12;
   for(int c:C.c[12*ac+bc]){
    int rd=d+12*inv[c/12%12],re=e+12*inv[c%12];
    for(int j=0;j<12;j++)R[id[rd+j]].set(id[re+inv[j]]);
   }
  }
 }
 return rectangle(0);
}
U queries=0,coarse=0,coarsebad=0,vol=0,passes=0,fail=0;bool stopped=false;
chrono::steady_clock::time_point startt;
double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-startt).count();}
void account(Ar t,int orbit){U w=orbit;for(int h:t)w*=N[h].wt;vol+=w;++passes;}
void refine(Ar t,int orbit){
 if(stopped)return;if(elapsed()>170){stopped=true;return;}queries++;
 if(certify(t,64)){account(t,orbit);return;}
 int k=-1;for(int j=0;j<3;j++)
  if(!N[t[j]].ch.empty()&&(k<0||N[t[j]].p.size()<N[t[k]].p.size()))k=j;
 if(k<0){
  if(certify(t,868)){account(t,orbit);return;}
  printf("INCOMPATIBLE %d %d %d %d %d\n",t[0],t[1],t[2],misses[0],misses[1]);
  fail++;stopped=true;return;
 }
 for(int z:N[t[k]].ch){Ar s=t;s[k]=z;refine(s,orbit);if(stopped)return;}
}
int main(){
 for(int &x:id)assert(scanf("%d",&x)==1);for(int &x:norma)assert(scanf("%d",&x)==1);
 for(int &x:inv)assert(scanf("%d",&x)==1);for(int r=0;r<20736;r++)lit[id[r]].push_back(r);
 int nn;assert(scanf("%d",&nn)==1);N.resize(nn);
 for(auto &t:N){int n,k;assert(scanf("%d%d%d",&t.wt,&n,&k)==3);t.p.resize(n);t.ch.resize(k);
  for(int &j:t.p){assert(scanf("%d",&j)==1);t.m.set(j);}for(int &j:t.ch)assert(scanf("%d",&j)==1);}
 startt=chrono::steady_clock::now();vector<pair<Ar,int>> bad;
 for(int a:N[0].ch)for(int b:N[0].ch)for(int c:N[0].ch){
  Ar t={a,b,c};if(Ar{b,c,a}<t||Ar{c,a,b}<t)continue;
  int orbit=a==b&&b==c?1:3;coarse++;queries++;
  if(certify(t,64))account(t,orbit);else{bad.push_back({t,orbit});coarsebad++;}
 }
 printf("coarse triples %llu initially inconclusive %llu\n",coarse,coarsebad);
 for(auto [t,o]:bad){refine(t,o);if(stopped)break;}
 if(!stopped)assert(vol==1ull*N[0].wt*N[0].wt*N[0].wt);
 printf("queries %llu certified boxes %llu certified ordered first-three tuples %llu exact failures %llu completed %d seconds %.2f\n",
 queries,passes,vol,fail,!stopped,elapsed());
}
'''
out=run(join,('\n'.join(inp)+'\n').encode()).decode();print(out,flush=True)
for l in out.splitlines():
    if l.startswith('INCOMPATIBLE'):
        print("tuple in ABCDE order (graph6, native-to-framework port order)",
              [(g6(i),orders[j]) for i,j in [origin[leaves[int(h)]] for h in l.split()[1:]]])
print("five-tuple volumes: minimal signatures, all nonempty signatures, labelled fragment/port choices",
      len(V)**5,len(seen)**5,(24*int(T.any(1).sum()))**5)
```
