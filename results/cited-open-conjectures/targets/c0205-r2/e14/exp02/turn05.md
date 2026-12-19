```python
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time
import networkx as nx

# Cross-check using only ordinary private light cuts: no fragment disjointness
# and no saturated-shore equations. Keep the matched controls separate.
def forest_classes():
    comps = {}
    for n in range(1, 13):
        comps[n] = {}
        for g in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
            if max(dict(g.degree()).values()) > 4:
                continue
            c = nx.bipartite.color(g)
            for k in (0, 1):
                X = [v for v in g if c[v] == k]
                Y = [v for v in g if c[v] != k]
                if max(len(X), len(Y)) > 6:
                    continue
                def rooted(v, p, rev):
                    return str(int((v in X) ^ rev)) + "(" + "".join(sorted(
                        rooted(t, v, rev) for t in g[v] if t != p)) + ")"
                a, b = (min(rooted(v, None, rev) for v in g) for rev in (0, 1))
                comps[n][a] = b, len(X), [sum(1 << j for j, x in enumerate(X)
                                                if x in g[y]) for y in Y]
    rows = []
    for h in (10, 11):
        seen = set()
        for sizes in ([(12,)] if h == 11 else [(s, 12-s) for s in range(1, 7)]):
            for parts in product(*(comps[s].items() for s in sizes)):
                if sum(t[1] for _, t in parts) != 6 or sum(len(t[2]) for _, t in parts) != 6:
                    continue
                key = min(tuple(sorted(a for a, _ in parts)), tuple(sorted(t[0] for _, t in parts)))
                if key in seen:
                    continue
                seen.add(key)
                H, off = [], 0
                for _, (_, n, r) in parts:
                    H.extend(m << off for m in r)
                    off += n
                ng = [0]*64
                for s in range(1, 64):
                    ng[s] = ng[s & (s-1)] | H[(s & -s).bit_length()-1]
                matched = int(all(s.bit_count() <= v.bit_count() for s, v in enumerate(ng)))
                rows.append((matched, h, *H))
    return sorted(rows)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <map>
#include <vector>
using namespace std;
using A=array<int,6>; using T=array<unsigned char,64>; using U=uint64_t;
int bc[64],lb[64];
A tr(A a){A t{};for(int i=0;i<6;i++)for(int s=a[i];s;s&=s-1)t[lb[s]]|=1<<i;return t;}
T unions(A a){T t{};for(int s=1;s<64;s++)t[s]=t[s&(s-1)]|a[lb[s]];return t;}
struct Rect{int I,J,need;};
struct Opt{int I,J,w,u;};
struct Edge{vector<Rect> r;vector<Opt> q;int off;};
struct Half{A m,d;T z,low;vector<U> sig;int code;};
struct Side{
 A h,m{}; T ng; int cap[64]{},ell,nw; bool rev;
 vector<Edge>* es;
 vector<vector<pair<int,int>>> cheap;
 vector<Half> good;
 Side(A a,int l):h(a),ng(unions(a)),ell(l){
  for(int s=1;s<64;s++){
   cap[s]=min(6-bc[s],3-bc[s]+bc[ng[s]]);
   for(int b=s;b;b&=b-1)cap[s]=min(cap[s],1+bc[h[lb[b]]]);
  }
 }
 void setup(vector<Edge>& e,bool reverse,int words){
  es=&e;rev=reverse;nw=words;
  for(auto&v:e){
   int d[64];fill_n(d,64,7);
   for(auto q:v.q){int s=rev?q.J:q.I,k=rev?q.u:q.w;d[s]=min(d[s],k);}
   cheap.emplace_back();
   for(int s=1;s<64;s++)if(d[s]<7){
    bool dom=false;for(int t=(s-1)&s;t;t=(t-1)&s)if(d[t]<=d[s]){dom=true;break;}
    if(!dom)cheap.back().emplace_back(s,d[s]);
   }
  }
 }
 void gen(int i,int ties){
  if(i<6){
   for(int m0=0;m0<64;m0++)if(bc[m0]==1+bc[h[i]]&&!((m0>>1)&~m0&ties)){
    m[i]=m0;gen(i+1,ties&~(m0^(m0>>1)));
   }return;
  }
  A t=tr(m),d;int pos=0;
  for(int j=0;j<6;j++){d[j]=bc[t[j]]-2;if(d[j]<0||d[j]>3)return;pos+=d[j]>0;}
  if(pos<3)return;
  T z,low;z[0]=low[0]=63;int sum[64]{};
  for(int s=1;s<64;s++){
   int p=s&(s-1),j=lb[s];z[s]=z[p]&m[j];low[s]=low[p]&t[j];sum[s]=sum[p]+d[j];
   if(bc[z[s]]>cap[s]||6-bc[low[s]]+sum[s]<bc[s]+3)return;
  }
  for(auto &v:cheap){
   bool ok=false;for(auto [s,k]:v)if(bc[z[s]]>=k){ok=true;break;}if(!ok)return;
  }
  vector<U> sig(nw);
  for(auto &v:*es){
   int n=0;for(auto q:v.q){
    if(rev?bc[z[q.J]]>=q.u:bc[z[q.I]]>=q.w)sig[v.off+n/64]|=U(1)<<(n%64);
    n++;
   }
  }
  A ix={0,1,2,3,4,5},dd,mm{};
  stable_sort(ix.begin(),ix.end(),[&](int a,int b){return d[a]<d[b];});
  int translate[64]{},code=0;
  for(int j=0;j<6;j++){dd[j]=d[ix[j]];code|=dd[j]<<(2*j);translate[1<<ix[j]]=1<<j;}
  for(int s=1;s<64;s++)translate[s]=translate[s&(s-1)]|translate[s&-s];
  for(int j=0;j<6;j++)mm[j]=translate[m[j]];
  T zz,ll;for(int s=0;s<64;s++){zz[s]=translate[z[s]];ll[translate[s]]=low[s];}
  good.push_back({mm,dd,zz,ll,move(sig),code});
 }
};
struct Bridge{A f;T n,t;};
map<int,vector<Bridge>> cache;
void fillF(vector<Bridge>& v,A&f,int i,const A&d,A col){
 if(i==6){
  T n=unions(f);for(int s=1;s<64;s++)if(bc[s]-bc[n[s]]>3)return;
  v.push_back({f,n,unions(tr(f))});return;
 }
 for(int m=0;m<64;m++)if(bc[m]==d[i]){
  A t=col;bool ok=true;for(int j=0;j<6;j++){t[j]-=(m>>j)&1;if(t[j]<0||t[j]>5-i){ok=false;break;}}
  if(ok){f[i]=m;fillF(v,f,i+1,d,t);}
 }
}
const vector<Bridge>& bridges(const Half&x,const Half&y){
 int key=x.code|(y.code<<12);auto [it,fresh]=cache.try_emplace(key);
 if(fresh){A f;fillF(it->second,f,0,x.d,y.d);}return it->second;
}
struct Stats{long long cls=0,loose=0,Fs=0,local=0,priv=0,strong=0;};
void direct(A H,const Half&x,const Half&y,const Bridge&f,Stats&st){
 auto diag=[](A zero){A p={0,1,2,3,4,5};do{
  bool ok=true;for(int i=0;i<6;i++)if(zero[i]>>p[i]&1){ok=false;break;}if(ok)return p;
 }while(next_permutation(p.begin(),p.end()));assert(false);return p;};
 A xx=tr(x.m),px=diag(xx),py=diag(y.m);
 int row[12]{},t[12]{};
 for(int i=0;i<6;i++)for(int j=0;j<6;j++){
  if(i!=j&&!(xx[i]>>px[j]&1))row[i]|=1<<j;
  if(i!=j&&!(y.m[i]>>py[j]&1))row[6+i]|=1<<(6+j);
  if(f.f[i]>>py[j]&1)row[i]|=1<<(6+j);
  if(H[i]>>px[j]&1)row[6+i]|=1<<j;
 }
 for(int i=0;i<12;i++)for(int b=row[i];b;b&=b-1)t[__builtin_ctz(b)]|=1<<i;
 auto reach=[](int start,int a,const int*r){
  int seen=1<<start,b=seen;while(b){int v=__builtin_ctz(b);b&=b-1;int add=r[v]&a&~seen;seen|=add;b|=add;}return seen;
 };
 vector<int> del;
 for(int s=0;s<4096;s++)if(__builtin_popcount(s)<=2){
  del.push_back(s);int a=4095^s,v=__builtin_ctz(a);
  if(reach(v,a,row)!=a||reach(v,a,t)!=a)return;
 }
 assert(del.size()==79);st.strong++;
 printf("HIT rows");for(int a:row)printf(" %d",a);puts("");printf("in,out");
 for(int v=0;v<12;v++)printf(" (%d,%d)",__builtin_popcount(t[v]),__builtin_popcount(row[v]));puts("");
 for(int i=0;i<12;i++)for(int b=row[i];b;b&=b-1){
  int j=__builtin_ctz(b),bit=1<<j;row[i]^=bit;int witness=-1;
  for(int s:del)if(!(s&((1<<i)|bit))&&!(reach(i,4095^s,row)&bit)){witness=s;break;}
  assert(witness>=0);printf("arc %d %d separator-mask %d\n",i,j,witness);row[i]^=bit;
 }
 fflush(stdout);exit(0);
}
void run(A H,int ell,Stats&st){
 Side y(H,ell),x(tr(H),ell);vector<Edge> e(ell+6);int ix[6][6],ne=0;
 for(int i=0;i<6;i++)for(int b=H[i];b;b&=b-1)ix[i][lb[b]]=ne++;
 for(int I=1;I<64;I++)for(int J=1;J<64;J++){
  int hit=y.ng[I]&J;if(bc[hit]!=1)continue;int j=lb[hit],tails=x.h[j]&I;
  if(bc[tails]!=1)continue;auto &v=e[ix[lb[tails]][j]];
  int need=10-bc[I]-bc[J];bool valid=false;
  for(int w=0;w<=y.cap[I];w++){
   int u=need-w;if(u>=0&&u<=x.cap[J]){valid=true;v.q.push_back({I,J,w,u});}
  }
  if(valid)v.r.push_back({I,J,need});
 }
 sort(e.begin(),e.end(),[](auto&a,auto&b){return a.q.size()<b.q.size();});
 int nw=0;for(auto &v:e){if(v.q.empty())return;v.off=nw;nw+=(v.q.size()+63)/64;}
 y.setup(e,false,nw);x.setup(e,true,nw);y.gen(0,31);x.gen(0,31);
 for(auto &a:y.good)for(auto &b:x.good){
  bool ok=true;
  for(auto &v:e){
   bool hit=false;for(unsigned i=0;i<(v.q.size()+63)/64;i++)if(a.sig[v.off+i]&b.sig[v.off+i]){hit=true;break;}
   if(!hit){ok=false;break;}
  }
  if(!ok)continue;st.loose++;
  for(auto &f:bridges(b,a)){
   st.Fs++;
   bool pass=true;
   for(int s=1;s<64;s++)if(6-bc[a.low[s]]+bc[f.t[s]]<bc[s]+3||
                            6-bc[b.low[s]]+bc[f.n[s]]<bc[s]+3){pass=false;break;}
   if(!pass)continue;st.local++;
   for(auto &v:e){
    bool hit=false;
    for(auto q:v.r){
     int Z=b.z[q.J],W=a.z[q.I];
     if(bc[Z]+bc[W]<q.need)continue;
     // Choose the actual X-row shore U. The largest opposing Y-column
     // shore then consists of exactly W minus the F-neighbors of U.
     for(int u=Z;;u=(u-1)&Z){if(bc[u]+bc[W&~f.n[u]]>=q.need){hit=true;break;}if(!u)break;}
     if(hit)break;
    }
    if(!hit){pass=false;break;}
   }
   if(pass){st.priv++;direct(H,b,a,f,st);}
  }
 }
}
int main(){
 for(int i=1;i<64;i++){bc[i]=__builtin_popcount(i);lb[i]=__builtin_ctz(i);}
 int match,h,prev=-1;Stats st;
 auto finish=[&](){if(prev>=0)printf("END matched=%d h=%d classes=%lld loosePairs=%lld Fcompletions=%lld fullLocalExpansion=%lld allPrivate=%lld strongAmongAllPrivate=%lld\n",
 prev/100,prev%100,st.cls,st.loose,st.Fs,st.local,st.priv,st.strong);fflush(stdout);};
 while(scanf("%d%d",&match,&h)==2){
  int k=match*100+h;if(k!=prev){finish();st=Stats{};prev=k;}
  A H;for(int &v:H)if(scanf("%d",&v)!=1)return 2;
  run(H,h-6,st);st.cls++;
 }finish();
}
'''
start = time.monotonic()
rows = forest_classes()
print("input counts", {(m,h):sum(r[:2] == (m,h) for r in rows) for m in (0,1) for h in (10,11)}, flush=True)
with TemporaryDirectory() as d:
    p = Path(d)
    (p/"cuts.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17",str(p/"cuts.cpp"),"-o",str(p/"cuts")],check=True)
    data = "".join(" ".join(map(str,r))+"\n" for r in rows).encode()
    try:
        log = subprocess.run([str(p/"cuts")],input=data,stdout=subprocess.PIPE,check=True,
                             timeout=max(1,282-(time.monotonic()-start))).stdout
    except subprocess.TimeoutExpired as e:
        print("TIME LIMIT: count only completed END lines")
        log = e.stdout or b""
    print(log.decode(),end="")
print("seconds",round(time.monotonic()-start,1))
```
