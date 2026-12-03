```python
import subprocess, tempfile, time
from pathlib import Path
from fractions import Fraction as F
from collections import Counter, defaultdict
from math import comb, factorial
from functools import lru_cache
import networkx as nx

start = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="ht26-splits-"))
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
constexpr int N=15,H=26;
using Tri=array<array<int,3>,H>;
using Ord=array<int,N>;
using U=uint32_t;
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
U bit(int i){return U(1)<<i;}

struct Map{
 int n,h,step[2][N][N]{},face[N][N]{},deg[N]{};
 Map(int n,const Tri&t):n(n),h(2*n-4){
  for(int f=0;f<h;f++) for(int j=0;j<3;j++){
   int u=t[f][j],v=t[f][(j+1)%3],w=t[f][(j+2)%3];
   assert(u!=v && v!=w && w!=u && !step[0][u][v]);
   step[0][u][v]=w+1;step[1][u][w]=v+1;face[u][v]=f;deg[u]++;
  }
 }
 pair<string,int> canon(vector<Ord>* orders=nullptr)const{
  int peak=0;
  for(int u=0;u<n;u++)for(int v=0;v<n;v++)if(step[0][u][v])
   peak=max(peak,(N*deg[u]+deg[v])*N+max(deg[step[0][u][v]-1],deg[step[1][u][v]-1]));
  string best,s;s.reserve(8*N);int aut=0;
  for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(step[0][a][b])
   for(const auto &rot:step){
    if((N*deg[a]+deg[b])*N+deg[rot[a][b]-1]!=peak)continue;
    int id[N]{},back[N],num=1;Ord ord{};
    ord[0]=a;back[a]=b;id[a]=1;s.clear();
    for(int j=0;j<num;j++){
     int u=ord[j],v=back[u];s.push_back(deg[u]);
     for(int k=0;k<deg[u];k++){
      if(!id[v]){ord[num]=v;id[v]=++num;back[v]=u;}
      s.push_back(id[v]);v=rot[u][v]-1;
     }
     assert(v==back[u]);
    }
    assert(num==n);
    if(!aut || s<best){best=s;aut=0;if(orders)orders->clear();}
    if(s==best){aut++;if(orders)orders->push_back(ord);}
   }
  return {best,aut};
 }
};

vector<Tri> level[N+1];
unordered_set<string> seen;
long long mass;
void add(int n,const Tri&t){
 Map m(n,t);auto [s,a]=m.canon();
 if(seen.insert(s).second){
  assert((12*(n-2))%a==0);
  mass+=12*(n-2)/a;level[n].push_back(t);
 }
}
void grow(int n){
 seen.clear();mass=0;
 if(n==6){
  Tri t{};
  for(int i=2;i<n;i++){int j=i+1==n?2:i+1;
   t[2*(i-2)]={0,i,j};t[2*(i-2)+1]={1,j,i};}
  add(n,t);
 }
 for(const Tri&t:level[n-1]){
  int z=n-1;Map m(z,t);
  for(int u=0;u<z;u++){
   int ring[N],d=m.deg[u],v=0;while(!m.step[0][u][v])v++;
   for(int i=0;i<d;i++){ring[i]=v;v=m.step[0][u][v]-1;}
   for(int i=0;i<d;i++)for(int j=i+2;j<d && j-i<=d-2;j++){
    Tri s=t;
    for(int l=i;l<j;l++)for(int &x:s[m.face[u][ring[l]]])if(x==u)x=z;
    s[m.h]={u,ring[i],z};s[m.h+1]={z,ring[j],u};add(n,s);
   }
  }
 }
 // Insert an octahedron into a triangular face, retaining its boundary.
 for(const Tri&t:level[n-3]){
  int oldh=2*(n-3)-4;
  for(int f=0;f<oldh;f++){
   Tri s=t;int q=oldh;
   for(int mask=1;mask<8;mask++){
    auto a=t[f];for(int j=0;j<3;j++)if(mask&(1<<j))a[j]=n-3+j;
    if(pc(mask)%2==0)swap(a[1],a[2]);
    s[mask==1?f:q++]=a;
   }
   assert(q==2*n-4);add(n,s);
  }
 }
 cout<<"M "<<n<<" "<<level[n].size()<<" "<<mass<<"\n";
}
struct Graph{
 U nb[H]{},orbit[H]{},all=(bit(H)-1);
 int oi[H]{},sizes[H]{},k=0,aut,alpha=0;
 vector<U> maximal;
 string g;
 Graph(const Tri&t){
  Map m(N,t);vector<Ord> ord;aut=m.canon(&ord).second;
  for(int f=0;f<H;f++)for(int j=0;j<3;j++)
   nb[f]|=bit(m.face[t[f][(j+1)%3]][t[f][j]]);
  for(int f=0;f<H;f++){
   assert(pc(nb[f])==3 && !(nb[f]&bit(f)));
   for(U s=nb[f];s;s&=s-1){int v=lo(s);assert((nb[v]&bit(f)) && !(nb[v]&nb[f]));}
  }
  g.push_back(63+H);int used=0,val=0;
  for(int j=1;j<H;j++)for(int i=0;i<j;i++){
   val=2*val+bool(nb[i]&bit(j));if(++used==6){g.push_back(63+val);val=used=0;}
  }
  if(used)g.push_back(63+(val<<(6-used)));
  U images[H]{};
  for(auto &o:ord){
   int p[N];for(int i=0;i<N;i++)p[ord[0][i]]=o[i];
   for(int f=0;f<H;f++){
    int a=p[t[f][0]],b=p[t[f][1]],c=p[t[f][2]];
    if(m.step[0][a][b]!=c+1)swap(a,b);
    assert(m.step[0][a][b]==c+1);images[f]|=bit(m.face[a][b]);
   }
  }
  U free=all;
  while(free){
   int a=lo(free);U s=images[a];assert((s&bit(a)) && !(s&~free));
   for(U r=s;r;r&=r-1){assert(images[lo(r)]==s);oi[lo(r)]=k;}
   sizes[k]=pc(s);orbit[k++]=s;free^=s;
  }
  enumerate(0,all,0);
 }
 void enumerate(U R,U P,U X){
  if(!P){if(!X){maximal.push_back(R);alpha=max(alpha,pc(R));}return;}
  int u=lo(X?X:P);
  for(U c=P&(nb[u]|bit(u));c;c&=c-1){
   int v=lo(c);U b=bit(v),ok=~(nb[v]|b);
   enumerate(R|b,P&ok,X&ok);P^=b;X|=b;
  }
 }
};
struct Col{U mask=0;int slack=-1;};
using LL=long long;
int den(const double *x,int k){
 for(int d=1;d<=100000;d++){
  bool ok=true;for(int j=0;j<k;j++)if(abs(x[j]*d-round(x[j]*d))>2e-6){ok=false;break;}
  if(ok)return d;
 }
 return 0;
}
bool solve(Graph &g){
 int k=g.k;double B[H][H]{};Col base[H];
 for(int i=0;i<k;i++){B[i][i]=1;base[i].mask=g.orbit[i]&-g.orbit[i];}
 double x[H],w[H];
 for(int it=0;it<800;it++){
  for(int i=0;i<k;i++){
   x[i]=w[i]=0;
   for(int j=0;j<k;j++){
    x[i]+=B[i][j]*g.sizes[j];if(base[j].slack<0)w[i]+=B[j][i];
   }
   if(x[i]<-1e-7)return false;
  }
  // Pricing oracle: for a signed price, delete negative-price vertices
  // from a maximum-price maximal set for the truncated price vector.
  double tab[4][256]{};U allowed=0;
  for(int b=0;b<4;b++)for(int j=0;j<8 && 8*b+j<H;j++){
   int v=8*b+j;double y=w[g.oi[v]];if(y>=0)allowed|=bit(v);
   for(int a=0;a<(1<<j);a++)tab[b][a+(1<<j)]=tab[b][a]+max(0.,y);
  }
  Col enter;double gain=-1e30;
  for(U s:g.maximal){
   double z=tab[0][s&255]+tab[1][(s>>8)&255]+tab[2][(s>>16)&255]+tab[3][s>>24]-1;
   if(z>gain+1e-11){gain=z;enter.mask=s&allowed;}
  }
  for(int i=0;i<k;i++)if(-w[i]>gain+1e-11){gain=-w[i];enter={0,i};}
  if(gain<1e-8){
   int d=den(x,k),e=den(w,k);if(!d || !e)return false;
   LL weight[H]{},cover[H]{},W=0,A=0,total=0;
   vector<pair<U,LL>> law;
   for(int i=0;i<k;i++){
    weight[i]=llround(w[i]*e);if(weight[i]<0)return false;W+=weight[i]*g.sizes[i];
    LL z=llround(x[i]*d);if(z<0)return false;
    if(base[i].slack>=0 || !z)continue;
    U s=base[i].mask;
    for(U q=s;q;q&=q-1)assert(!(g.nb[lo(q)]&s));
    law.emplace_back(s,z);total+=z;
    for(int j=0;j<k;j++)cover[j]+=z*pc(s&g.orbit[j]);
   }
   if(!total || !W)return false;
   for(U s:g.maximal){
    LL a=0;for(U q=s;q;q&=q-1)a+=weight[g.oi[lo(q)]];A=max(A,a);
   }
   if(!A)return false;
   for(int i=0;i<k;i++)if(total*g.sizes[i]*A>cover[i]*W)return false;
   cout<<"R "<<g.g<<" "<<g.alpha<<" "<<g.aut<<" "<<W<<" "<<A<<" "<<total<<" "<<it;
   for(auto [s,z]:law)cout<<" "<<s<<":"<<z;
   cout<<" |";for(int v=0;v<H;v++)cout<<" "<<weight[g.oi[v]];
   cout<<"\n";return true;
  }
  int col[H]{};
  if(enter.slack>=0)col[enter.slack]=-1;
  else for(U q=enter.mask;q;q&=q-1)col[g.oi[lo(q)]]++;
  double dir[H]{};int leave=-1;
  for(int i=0;i<k;i++){
   for(int j=0;j<k;j++)dir[i]+=B[i][j]*col[j];
   if(dir[i]<=1e-8)continue;
   if(leave==-1){leave=i;continue;}
   double a=x[i]/dir[i]-x[leave]/dir[leave];
   if(abs(a)<1e-9){
    for(int j=0;j<k;j++){
     a=B[i][j]/dir[i]-B[leave][j]/dir[leave];if(abs(a)>1e-9)break;
    }
   }
   if(a< -1e-9)leave=i;
  }
  if(leave==-1)return false;
  for(int j=0;j<k;j++)B[leave][j]/=dir[leave];
  for(int i=0;i<k;i++)if(i!=leave && abs(dir[i])>1e-12)
   for(int j=0;j<k;j++)B[i][j]-=dir[i]*B[leave][j];
  base[leave]=enter;
 }
 return false;
}
int main(){
 ios::sync_with_stdio(false);
 for(int n=6;n<=N;n++)grow(n);
 for(const Tri&t:level[N]){Graph g(t);if(!solve(g))cout<<"? "<<g.g<<"\n";}
}
'''
(work/"run.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","-o",str(work/"run"),str(work/"run.cpp")],
               check=True,timeout=40)
out = subprocess.check_output([str(work/"run")],timeout=238)
print("generation and pricing seconds:",round(time.monotonic()-start,2),flush=True)

def rooted(n):
    m=n-3
    return 2*factorial(4*m+1)//(factorial(m+1)*factorial(3*m+2))

def target(n):
    return sum((-1)**k*F(n-2,n-k-2)*rooted(n-k)*comb(2*(n-k)-4,k)
               for k in range(n-2) if k<=2*(n-k)-4)

counts, alph, examples, failures = Counter(), Counter(), {}, []
best_iters=0
for line in out.decode().splitlines():
    p=line.split()
    if p[0]=="M":
        n,c,actual=map(int,p[1:]); goal=target(n)
        print("triangulation order, classes, rooted mass, target:",n,c,actual,goal,flush=True)
        assert actual<=goal
        if n==15: complete=(actual==goal); census=c
    elif p[0]=="?":
        failures.append(p[1])
    else:
        bar=p.index("|")
        g=p[1]; a,aut,W,A,total,it=map(int,p[2:8])
        q=F(W,A);counts[q]+=1;alph[a]+=1;best_iters=max(it,best_iters)
        row=(g,a,aut,W,A,total,[tuple(map(int,t.split(":"))) for t in p[8:bar]],
             list(map(int,p[bar+1:])))
        if q not in examples or len(row[6])<len(examples[q][6]):
            examples[q]=row
        if 3*W>8*A:
            G=nx.from_graph6_bytes(g.encode())
            assert nx.is_connected(G) and nx.check_planarity(G)[0] and nx.node_connectivity(G)>=3
            assert set(dict(G.degree()).values())=={3} and not any(nx.triangles(G).values())
            adj=[sum(1<<j for j in G[i]) for i in G]
            w=row[-1]
            @lru_cache(None)
            def mwis(s):
                if not s:return 0
                b=s&-s;v=b.bit_length()-1
                return max(mwis(s^b),w[v]+mwis((s^b)&~adj[v]))
            assert sum(w)==W and mwis((1<<len(G))-1)==A
            print("EXACT OBSTRUCTION:",row,"D=",3*W-8*A,flush=True)
assert sum(counts.values())+len(failures)==census
print("complete census:",complete,"exact optima:",sum(counts.values()),
      "unresolved:",len(failures),"largest pivot count:",best_iters)
if failures: print("unresolved graph6:",failures[:100])
print("alpha histogram:",dict(sorted(alph.items())))
print("chi_f histogram:",{str(q):counts[q] for q in sorted(counts)})
if counts:
    top=examples[max(counts)]
    g,a,aut,W,A,total,law,w=top
    G=nx.from_graph6_bytes(g.encode()); assert nx.check_planarity(G)[0] and nx.node_connectivity(G)==3
    autom=list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    assert len(autom)==aut
    cov=[0]*26
    for mask,m in law:
        I=[v for v in G if mask>>v&1]
        assert G.subgraph(I).number_of_edges()==0
        for perm in autom:
            for v in I:cov[perm[v]]+=m
    nb=[sum(1<<j for j in G[v]) for v in range(26)]
    @lru_cache(None)
    def exact(s):
        if not s:return 0
        b=s&-s;v=b.bit_length()-1
        return max(exact(s^b),w[v]+exact((s^b)&~nb[v]))
    assert sum(w)==W and exact((1<<26)-1)==A and F(total*aut,min(cov))==F(W,A)
    print("extremal certificate (g6,alpha,aut,W,A,total,mask:multiplicity,weights):",top)
    print("extremal marginals:",dict(Counter(str(F(c,total*aut)) for c in cov)))
print("elapsed:",round(time.monotonic()-start,2),flush=True)
```
