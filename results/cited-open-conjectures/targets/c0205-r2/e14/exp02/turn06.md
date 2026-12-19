```python
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time
import networkx as nx

def unmatched_forests():
    comp = {}
    for n in range(1, 13):
        comp[n] = {}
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
                comp[n][a] = b, len(X), [sum(1 << j for j, x in enumerate(X)
                                              if x in g[y]) for y in Y]
    for h in (10, 11):
        seen = set()
        for sizes in ([(12,)] if h == 11 else [(s, 12-s) for s in range(1, 7)]):
            for parts in product(*(comp[s].items() for s in sizes)):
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
                if any(s.bit_count() > v.bit_count() for s, v in enumerate(ng)):
                    yield (h, *H)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <map>
#include <vector>
using namespace std;
using A=array<int,6>; using T=array<unsigned char,64>; using U=uint64_t;
int pc(int s){return __builtin_popcount(s);}
int pop(U s){return __builtin_popcountll(s);}
int lo(int s){return __builtin_ctz(s);}
A tr(A a){A t{};for(int i=0;i<6;i++)for(int s=a[i];s;s&=s-1)t[lo(s)]|=1<<i;return t;}
T unions(A a){T t{};for(int s=1;s<64;s++)t[s]=t[s&(s-1)]|a[lo(s)];return t;}
struct Opt{int I,J,w,u;};
struct Edge{vector<Opt> q;int off;};
struct Half{A m,d;T low;vector<U> sig;};
struct Side{
 A h,m{};T ng;int cap[64]{};
 vector<Half> good;
 Side(A a):h(a),ng(unions(a)){
  for(int s=1;s<64;s++){
   cap[s]=min(6-pc(s),3-pc(s)+pc(ng[s]));
   for(int b=s;b;b&=b-1)cap[s]=min(cap[s],1+pc(h[lo(b)]));
  }
 }
 vector<vector<pair<int,int>>> cheap;
 void gen(const vector<Edge>& e,bool rev,int nw,int i=0,int ties=31){
  if(!i)for(auto&v:e){
   int d[64];fill_n(d,64,7);
   for(auto q:v.q){int s=rev?q.J:q.I,k=rev?q.u:q.w;d[s]=min(d[s],k);}
   cheap.emplace_back();
   for(int s=1;s<64;s++)if(d[s]<7){
    bool dom=false;for(int t=(s-1)&s;t;t=(t-1)&s)if(d[t]<=d[s]){dom=true;break;}
    if(!dom)cheap.back().emplace_back(s,d[s]);
   }
  }
  if(i<6){
   for(int r=0;r<64;r++)if(pc(r)==1+pc(h[i])&&!((r>>1)&~r&ties)){
    m[i]=r;gen(e,rev,nw,i+1,ties&~(r^(r>>1)));
   }return;
  }
  A t=tr(m),d;int pos=0;
  for(int j=0;j<6;j++){d[j]=pc(t[j])-2;if(d[j]<0||d[j]>3)return;pos+=d[j]>0;}
  if(pos<3)return;
  T z,low;z[0]=low[0]=63;int sum[64]{};
  for(int s=1;s<64;s++){
   int p=s&(s-1),j=lo(s);z[s]=z[p]&m[j];low[s]=low[p]&t[j];sum[s]=sum[p]+d[j];
   if(pc(z[s])>cap[s]||6-pc(low[s])+sum[s]<pc(s)+3)return;
  }
  for(auto &v:cheap){
   bool ok=false;for(auto [s,k]:v)if(pc(z[s])>=k){ok=true;break;}if(!ok)return;
  }
  vector<U> sig(nw);
  for(auto &v:e){int n=0;for(auto q:v.q){
   if(rev?pc(z[q.J])>=q.u:pc(z[q.I])>=q.w)sig[v.off+n/64]|=U(1)<<(n%64);
   n++;
  }}
  good.push_back({m,d,low,move(sig)});
 }
};
struct Cut{U mask;int a,s;};
U rect[64][64],rm[6],cm[6];vector<int> sep,alive;
struct Stats{
 int classes=0;long long pairs=0,local=0,empty=0,hist[12]{},nodes=0,minsets=0;
};
A diagonal(A zero){
 A p={0,1,2,3,4,5};do{bool ok=true;for(int i=0;i<6;i++)if(zero[i]>>p[i]&1){ok=false;break;}
 if(ok)return p;}while(next_permutation(p.begin(),p.end()));abort();
}
int reach(int src,int alive,const int*r){
 int seen=1<<src,front=seen;while(front){int v=lo(front);front&=front-1;
 int add=r[v]&alive&~seen;seen|=add;front|=add;}return seen;
}
void replay(const int*L,U H,int witness[36],bool&strong){
 int r[12],t[12]{};copy_n(L,12,r);
 for(int i=0;i<6;i++)r[6+i]|=(H>>(6*i))&63;
 for(int i=0;i<12;i++)for(int b=r[i];b;b&=b-1)t[lo(b)]|=1<<i;
 strong=true;
 for(int a:alive){int v=lo(a);if(reach(v,a,r)!=a||reach(v,a,t)!=a){strong=false;return;}}
 fill_n(witness,36,-1);
 for(U b=H;b;b&=b-1){
  int e=__builtin_ctzll(b),i=6+e/6,j=e%6;r[i]^=1<<j;
  for(int a:alive)if((a&(1<<i))&&(a&(1<<j))&&!(reach(i,a,r)&(1<<j))){witness[e]=4095^a;break;}
  r[i]^=1<<j;
 }
}
bool unmatched_forest(U H){
 int par[12];for(int i=0;i<12;i++)par[i]=i;
 auto root=[&](int i){while(i!=par[i])i=par[i];return i;};
 A a;for(int i=0;i<6;i++){
  a[i]=(H>>(6*i))&63;
  for(int s=a[i];s;s&=s-1){int u=root(6+i),v=root(lo(s));if(u==v)return false;par[u]=v;}
 }
 T ng=unions(a);for(int s=1;s<64;s++)if(pc(ng[s])<pc(s))return true;return false;
}
void search(const vector<Cut>&cuts,const A&rd,const A&cd,U h,U avail,const int*L,Stats&st){
 st.nodes++;
 for(int i=0;i<6;i++)for(auto [m,d]:{make_pair(rm[i],rd[i]),make_pair(cm[i],cd[i])}){
  int n=pop(h&m);if(n>d||n+pop(avail&m)<d)return;if(n==d)avail&=~m;
 }
 U priv=0,branch=0;int best=37;
 for(auto q:cuts){
  U z=h&q.mask;
  if(z){if(!(z&(z-1)))priv|=z;}
  else{U opt=q.mask&avail;int n=pop(opt);if(!n)return;if(n<best){best=n;branch=opt;}}
 }
 if(priv!=h)return;
 if(best==37){
  for(int i=0;i<6;i++)if(pop(h&rm[i])!=rd[i]||pop(h&cm[i])!=cd[i])return;
  if(!unmatched_forest(h))return;
  st.minsets++;int wit[36];bool strong;replay(L,h,wit,strong);assert(strong);
  int r[12],t[12]{};copy_n(L,12,r);for(int i=0;i<6;i++)r[6+i]|=(h>>(6*i))&63;
  for(int i=0;i<12;i++)for(int b=r[i];b;b&=b-1)t[lo(b)]|=1<<i;
  printf("HIT rows");for(int a=0;a<12;a++)printf(" %d",r[a]);puts("");printf("in,out");
  for(int a=0;a<12;a++){printf(" (%d,%d)",pc(t[a]),pc(r[a]));assert(pc(t[a])!=3||pc(r[a])!=3);}puts("");
  for(int i=0;i<12;i++)for(int b=r[i];b;b&=b-1){
   int j=lo(b),s=-1;r[i]^=1<<j;for(int a:alive)if((a&(1<<i))&&(a&(1<<j))&&!(reach(i,a,r)&(1<<j))){s=4095^a;break;}
   assert(s>=0);printf("arc %d %d separator-mask %d\n",i,j,s);r[i]^=1<<j;
  }
  fflush(stdout);exit(0);
 }
 for(U b=branch;b;b&=b-1){U bit=b&-b;avail&=~bit;search(cuts,rd,cd,h|bit,avail,L,st);}
}
void literal(A H,const Half&x,const Half&y,A F,Stats&st){
 st.local++;
 A xx=tr(x.m),px=diagonal(xx),py=diagonal(y.m),rd{},cd{};
 int L[12]{};U orig=0;
 for(int i=0;i<6;i++)for(int j=0;j<6;j++){
  if(i!=j&&!(xx[i]>>px[j]&1))L[i]|=1<<j;
  if(i!=j&&!(y.m[i]>>py[j]&1))L[i+6]|=1<<(j+6);
  if(F[i]>>py[j]&1)L[i]|=1<<(j+6);
  if(H[i]>>px[j]&1){orig|=U(1)<<(6*i+j);rd[i]++;cd[j]++;}
 }
 int ng[4096]{};bool saw[4096]{},empty=false;vector<Cut> raw,cuts;
 for(int a=1;a<4096;a++){
  ng[a]=ng[a&(a-1)]|L[lo(a)];int b=4095^a,ext=ng[a]&b;
  if(pc(b)<3||pc(ext)>2)continue;
  for(int s:sep)if(!(s&~b)&&!(ext&~s)){
   int I=a>>6,J=(b^s)&63,key=64*I+J;
   if(!saw[key]){saw[key]=true;U m=rect[I][J];raw.push_back({m,a,s});empty|=!m;}
  }
 }
 sort(raw.begin(),raw.end(),[](Cut a,Cut b){return pop(a.mask)<pop(b.mask);});
 for(auto q:raw){bool keep=true;for(auto t:cuts)if((t.mask&q.mask)==t.mask){keep=false;break;}if(keep)cuts.push_back(q);}
 bool hit=true;U priv=0;
 for(auto q:cuts){U z=q.mask&orig;if(!z)hit=false;else if(!(z&(z-1)))priv|=z;}
 int wit[36];bool isStrong;replay(L,orig,wit,isStrong);assert(hit==isStrong);
 if(hit){
  U checked=0;for(U b=orig;b;b&=b-1)if(wit[__builtin_ctzll(b)]>=0)checked|=b&-b;
  assert(checked==priv);st.hist[pop(priv)]++;
 }
 if(empty){st.empty++;return;}
 search(cuts,rd,cd,0,(U(1)<<36)-1,L,st);
}
void bridge(int i,A&F,A col,A H,const Half&x,const Half&y,Stats&st){
 if(i==6){
  T n=unions(F),t=unions(tr(F));
  for(int s=1;s<64;s++)if(pc(s)-pc(n[s])>3||6-pc(x.low[s])+pc(n[s])<pc(s)+3||
                          6-pc(y.low[s])+pc(t[s])<pc(s)+3)return;
  literal(H,x,y,F,st);return;
 }
 for(int m=0;m<64;m++)if(pc(m)==x.d[i]){
  A t=col;bool ok=true;for(int j=0;j<6;j++){t[j]-=(m>>j)&1;if(t[j]<0||t[j]>5-i){ok=false;break;}}
  if(ok){F[i]=m;bridge(i+1,F,t,H,x,y,st);}
 }
}
void run(A H,int h,Stats&st){
 Side y(H),x(tr(H));vector<Edge> e(h);int ix[6][6],ne=0;
 for(int i=0;i<6;i++)for(int b=H[i];b;b&=b-1)ix[i][lo(b)]=ne++;
 for(int I=1;I<64;I++)for(int J=1;J<64;J++){
  int z=y.ng[I]&J;if(pc(z)!=1)continue;int j=lo(z),t=x.h[j]&I;if(pc(t)!=1)continue;
  for(int w=0;w<=y.cap[I];w++){int u=10-pc(I)-pc(J)-w;if(u>=0&&u<=x.cap[J])e[ix[lo(t)][j]].q.push_back({I,J,w,u});}
 }
 sort(e.begin(),e.end(),[](auto&a,auto&b){return a.q.size()<b.q.size();});
 int nw=0;for(auto &v:e){if(v.q.empty())return;v.off=nw;nw+=(v.q.size()+63)/64;}
 y.gen(e,false,nw);x.gen(e,true,nw);
 for(auto &a:y.good)for(auto &b:x.good){
  bool ok=true;for(auto &v:e){
   bool pass=false;for(unsigned i=0;i<(v.q.size()+63)/64;i++)if(a.sig[v.off+i]&b.sig[v.off+i]){pass=true;break;}
   if(!pass){ok=false;break;}
  }
  if(ok){st.pairs++;A F;bridge(0,F,a.d,H,b,a,st);}
 }
}
int main(){
 for(int s=0;s<4096;s++){if(pc(s)==2)sep.push_back(s);if(pc(s)<=2)alive.push_back(4095^s);}
 assert(sep.size()==66&&alive.size()==79);
 for(int i=0;i<6;i++)for(int j=0;j<6;j++){U bit=U(1)<<(6*i+j);rm[i]|=bit;cm[j]|=bit;
  for(int I=0;I<64;I++)if(I>>i&1)for(int J=0;J<64;J++)if(J>>j&1)rect[I][J]|=bit;
 }
 Stats st[2];int h;while(scanf("%d",&h)==1){A H;for(int &v:H)if(scanf("%d",&v)!=1)return 2;
  run(H,h,st[h-10]);st[h-10].classes++;}
 for(int j=0;j<2;j++){auto&s=st[j];printf("END h=%d classes=%d loosePairs=%lld literalLightInstances=%lld emptyMask=%lld transversalNodes=%lld admissibleMinimalHitters=%lld strongHistogram(criticalHeavy:count)",
  j+10,s.classes,s.pairs,s.local,s.empty,s.nodes,s.minsets);
  for(int k=0;k<12;k++)if(s.hist[k])printf(" %d:%lld",k,s.hist[k]);puts("");}
}
'''
start = time.monotonic()
rows = list(unmatched_forests())
assert [sum(r[0] == h for r in rows) for h in (10, 11)] == [185, 92]
with TemporaryDirectory() as d:
    p = Path(d)
    (p/"literal.cpp").write_text(src)
    subprocess.run(["g++", "-std=c++17", "-O3", str(p/"literal.cpp"), "-o", str(p/"literal")], check=True)
    data = "".join(" ".join(map(str, r))+"\n" for r in rows).encode()
    try:
        log = subprocess.run([str(p/"literal")], input=data, stdout=subprocess.PIPE,
                             timeout=max(1, 280-(time.monotonic()-start)), check=True).stdout
        print(log.decode(), end="")
    except subprocess.TimeoutExpired as e:
        print("TIME LIMIT", (e.stdout or b"").decode())
print("seconds", round(time.monotonic()-start, 1))
```
