```python
from itertools import permutations, combinations
from collections import Counter
from pathlib import Path
import base64, zlib, tempfile, subprocess
import networkx as nx
from pysat.solvers import Glucose3

# Replace the rectangular-core shortcut by exact low-mask relations.
# Keep the masks correlated through each core and propagate sets through
# arbitrary changes of round, repetition count, and rail permutation.
blob=r"""c-mEz+iu%142JLhQk14Dl;gBYkb3G?WK3aW@s<D%3bb}x?A=GoC*{WAXCC!a_FYqDtH-OxY;~ZVpU)-R?%W=cwwbH1;7psjui()ze|Z<*|3egB|9x@f6(CZ!ZmKt!>=TuWDhmPR{TCPoIq>_>iu1;p&k6!gHeoy2AC;rYey!Fp**%YBltHQ4*WOQcx_Ud$(A7`U3rXzihlA0+G;{o>u?|;YL9=r!xW(@bKm*?UumbQSep<i+0pX~i%{KiCf(f(tVlmv&f(Jlj6EEdv$!+f8^po4njes6Nd*m^WgZCjF15O9vTvA?T8^`#IQ%7uA**9QGD^L+ha1LgCUxHoq`T}6gb@-Z$!T3Ars}bHsGo{q1)lFsbl7`9;UQjDA6ci4KO}PY%8ikHHD2YK<kRW_ZbVi>@$Fc`gET}P+{X<H%Grrz#p)Y;fNHA%{m^SK5ZnU4Vlia0pZ+*DK8L#Y38a<UaSEaWa&Zu!*C?lSdn-jeeMJw?}B&F4W#WrpsqGoSckT2my-y-X5jv#m`DLt=Xa$d&tyq6uNN}eURy^%enD}%5%DSC8@42(;G@a&f(lyFLN1(RIC0vFtIFz0&m6DFm)63DlT5S&QYNp3q|(T;-)GT15@R>q}>b6=v)9gncV0$T00=gOYHBV%Ui{PbBJEimrquS`W@@sD4Q&@t{QqG9iq@o@-7k=^Dl2|nwb`&-ySD`Q-&%M&l7p48yGQCpQiQaq9Lt@&rPCFH%e<4@*f_#(w0)PH@0n?V"""
caps=[nx.from_graph6_bytes(s) for s in zlib.decompress(base64.b85decode(blob)).splitlines()]
P=list(permutations(range(5)))
def canon(w):
    return min(tuple(tuple(sorted((p[i],p[j]))) for i,j in w) for p in P)
words=sorted({canon(w) for es in (((0,1),(1,2),(2,3),(3,4),(0,4)),
                                  ((0,1),(0,1),(2,3),(2,4),(3,4)))
              for w in set(permutations(es))})
def block(w):
    g=nx.Graph();rr=[[] for _ in range(5)]
    for j,(a,b) in enumerate(w):
        g.add_edge(2*j,2*j+1)
        for i,v in ((a,2*j),(b,2*j+1)):
            if rr[i]:g.add_edge(rr[i][-1],v)
            rr[i].append(v)
    return g,[r[0] for r in rr],[r[-1] for r in rr]
def core(w):
    g,f,e=block(w);cs=[]
    for i in g:
        vs=[4*i+c+1 for c in range(4)]
        cs.append(vs);cs.extend([-a,-b] for a,b in combinations(vs,2))
        for j,d in nx.single_source_shortest_path_length(g,i,cutoff=3).items():
            if j<i:cs.extend([-4*i-c-1,-4*j-c-1] for c,k in enumerate((1,1,2,3)) if d<=k)
    for i in e:
        for j in (i,*g[i]):cs.append([-(4*j+4)])
    rows=[0]*16
    with Glucose3(bootstrap_with=cs) as s:
        for a in range(16):
            aa=[4*v+1+(1^(a>>i&1)) for i,v in enumerate(f)]
            for b in range(32):
                if s.solve(assumptions=aa+[4*v+1+(b>>i&1) for i,v in enumerate(e)]):
                    rows[a]|=1<<min(b,31^b)
    return rows
def record(g,p,ends=(),clear=0):
    return " ".join(map(str,[len(g),g.number_of_edges(),*(x for e in g.edges() for x in e),
                             *p,len(ends),*ends,clear]))+"\n"
data="".join(record(g,[v for v in g if g.degree(v)==2]) for g in caps)
for w in words:
    g,f,e=block(w);data+=record(g,f,e,1)+record(g,e,f,0)
for w in words:
    for n in range(1,8):data+=" ".join(map(str,core(w*n)))+"\n"

cpp=r'''
#include <bits/stdc++.h>
using namespace std;
using W=uint64_t;using U=uint16_t;using V=vector<int>;using R=array<U,16>;
const int P=18,K=1889568,pw[]={1,18,324,5832,104976},rad[]={1,1,2,3};
int A[P],B[P],D[P],id[4][4][2],lo[120][5832],hi[120][324],stamp[K],epoch;
V mate[P];
vector<pair<int,int>> sig[148];
// Each cell is the set of tolerated inner mask orbits, or 1 for a cap.
static U acc[44][K];static W ca[104][(K+63)/64];
static R joins[22][22][120],cores[22][7];
static U initial[22][104][120],ending[22][104][120];
void init(){
 int z=0;for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)for(int d=(a==3||b==3);d<=1;d++)
 {A[z]=a;B[z]=b;D[z]=d;id[a][b][d]=z++;}
 for(int u=0;u<P;u++)for(int v=0;v<P;v++)if(A[u]==B[v]&&B[u]==A[v]&&D[u]+D[v]-(A[u]==3)-(B[u]==3)<=1)mate[u].push_back(v);
 array<int,5> p={0,1,2,3,4};int k=0;
 do{
  for(int s=0;s<5832;s++)lo[k][s]=s%18*pw[p[0]]+(s/18%18)*pw[p[1]]+s/324*pw[p[2]];
  for(int s=0;s<324;s++)hi[k][s]=s%18*pw[p[3]]+s/18*pw[p[4]];k++;
 }while(next_permutation(p.begin(),p.end()));
}
struct Gen{
 int n,nb[24]{},p[5],e[5],ne,ds[24][24]{},ord[24]{},near[24][4]{},used[4]{},col[24]{},lim[24]{},forbid=0;
 static U mask[K];V states;
 void dfs(int i){
  if(i==n+5){
   int m=0;for(int j=0;j<ne;j++)m|=col[e[j]]<<j;m=min(m,31^m);
   int s=0;for(int j=0;j<5;j++)s+=pw[j]*id[col[p[j]]][col[n+j]][!!(used[3]&(nb[p[j]]|1<<p[j]))];
   if(!mask[s])states.push_back(s);mask[s]|=1u<<m;return;
  }
  int x=ord[i];for(int c=0;c<lim[x];c++)if(!(used[c]&near[x][c])&&!(c==3&&(forbid>>x&1))){
   col[x]=c;used[c]^=1<<x;dfs(i+1);used[c]^=1<<x;}
 }
 void read(int t){
  int m;cin>>n>>m;while(m--){int a,b;cin>>a>>b;nb[a]|=1<<b;nb[b]|=1<<a;}
  for(int j=0;j<5;j++){cin>>p[j];nb[p[j]]|=1<<(n+j);nb[n+j]=1<<p[j];}
  cin>>ne;for(int j=0;j<ne;j++)cin>>e[j];int clear;cin>>clear;
  int N=n+5;fill(lim,lim+N,4);
  for(int j=0;j<ne;j++){lim[e[j]]=2;if(clear)forbid|=(1<<e[j])|nb[e[j]];}
  for(int i=0;i<N;i++)for(int j=0;j<N;j++)ds[i][j]=(i==j?0:(nb[i]>>j&1)?1:99);
  for(int k=0;k<N;k++)for(int i=0;i<N;i++)for(int j=0;j<N;j++)ds[i][j]=min(ds[i][j],ds[i][k]+ds[k][j]);
  int vis=0;for(int i=0;i<N;i++){
   int best=-1,score=-1;for(int j=0;j<N;j++)if(!(vis>>j&1)){
    int s=0;for(int k=0;k<N;k++)if(vis>>k&1)s+=ds[j][k]==1?100:ds[j][k]==2?30:ds[j][k]==3?7:0;
    s=s*4+__builtin_popcount((unsigned)nb[j])+(lim[j]==2?55:0);if(s>score){best=j;score=s;}}
   ord[i]=best;vis|=1<<best;for(int c=0;c<4;c++)for(int j=0;j<N;j++)if(ds[best][j]<=rad[c])near[best][c]|=1<<j;}
  dfs(0);for(int s:states){sig[t].push_back({s,mask[s]});mask[s]=0;}
 }
};U Gen::mask[K];
void matches(int c,int s,int i,int h,U m){
 if(i==5){if(c<104)ca[c][h>>6]|=W(1)<<(h&63);else acc[c-104][h]|=m;return;}
 for(int t:mate[s%18])matches(c,s/18,i+1,h+pw[i]*t,m);
}
U apply_(U s,const R&r){U t=0;for(;s;s&=s-1)t|=r[__builtin_ctz(s)];return t;}
vector<U> minimal(set<U>s){
 vector<U> v(s.begin(),s.end()),r;
 // Numeric ordering places every proper subset before its supersets.
 for(U x:v){bool ok=true;for(U y:r)if((x&y)==y){ok=false;break;}if(ok)r.push_back(x);}return r;
}
int main(){
 init();for(int c=0;c<148;c++){Gen().read(c);for(auto [s,m]:sig[c])matches(c,s,0,0,m);}
 assert(sig[0].size()==1840);
 for(auto &hs:cores)for(auto &r:hs)for(U&x:r){int t;cin>>t;x=t;}
 for(int h=0;h<22;h++)for(int side=0;side<2;side++){
  const auto &v=sig[104+2*h+side];
  for(int p=0;p<120;p++){
   vector<pair<int,int>> tv;tv.reserve(v.size());
   for(auto [s,m]:v)tv.push_back({lo[p][s%5832]+hi[p][s/5832],m});
   for(int c=0;c<104;c++){
    U t=0;for(auto [s,m]:tv)if((m&~t)&&(ca[c][s>>6]>>(s&63)&1))t|=m;
    (side?ending:initial)[h][c][p]=t;
   }
   if(side)for(int j=0;j<22;j++){
    auto &r=joins[h][j][p];for(auto [s,m]:tv){U t=acc[2*j][s];if(t)for(;m;m&=m-1)r[__builtin_ctz(m)]|=t;}
   }
  }
 }
 vector<U> ends[22],seeds[22];vector<R> bridges[22][22];
 for(int h=0;h<22;h++){
  set<U> a,b;
  for(int c=0;c<104;c++)for(int p=0;p<120;p++){a.insert(initial[h][c][p]);b.insert(ending[h][c][p]);}
  seeds[h]=minimal(a);ends[h]=minimal(b);
  for(int j=0;j<22;j++){
   set<R> s(begin(joins[h][j]),end(joins[h][j]));bridges[h][j].assign(s.begin(),s.end());
  }
 }
 cout<<"Interface tests: "<<2*22*104*120<<" cap directions and "<<22*22*120<<" bridge matrices."<<endl;
 for(int k=1;k<=3;k++){
  // Exponents k+2,...,2(k+2)-1 generate every exponent >= k+2
  // by splitting a long run into a concatenation of certified runs.
  vector<R> rules[22];
  for(int h=0;h<22;h++){set<R> q;for(int n=k;n<=2*k+1;n++)q.insert(cores[h][n-1]);rules[h].assign(q.begin(),q.end());}
  vector<U> basis[22];deque<tuple<int,U,int>> Q;
  auto insert=[&](int h,U t,int depth){
   auto &b=basis[h];for(U x:b)if((x&t)==x)return;
   b.erase(remove_if(b.begin(),b.end(),[&](U x){return (x&t)==t;}),b.end());b.push_back(t);Q.emplace_back(h,t,depth);
  };
  for(int h=0;h<22;h++)for(U s:seeds[h])for(auto &r:rules[h])insert(h,apply_(s,r),1);
  int expanded=0,depth=0,failed=0;long long tests=0;
  while(!Q.empty()&&!failed){
   auto [h,s,d]=Q.front();Q.pop_front();auto &b=basis[h];if(find(b.begin(),b.end(),s)==b.end())continue;
   expanded++;depth=max(depth,d);for(U t:ends[h])if(!(s&t)){failed=d;break;}
   if(failed)break;
   for(int j=0;j<22;j++)for(auto &bridge:bridges[h][j]){
    U t=apply_(s,bridge);for(auto &r:rules[j]){insert(j,apply_(t,r),d+1);tests++;}
   }
  }
  int live=0,least=16;for(auto &v:basis)for(U x:v){live++;least=min(least,__builtin_popcount(x));}
  cout<<"All exponents >= "<<k+2<<": saturated and accepts every closing cap "<<!failed
      <<", expanded "<<expanded<<", distinct-rule extensions checked "<<tests<<", remaining basis "<<live
      <<", least output-orbit count "<<least<<", max expanded rounds "<<depth<<", failed restricted depth "<<failed<<endl;
 }
}
'''
with tempfile.TemporaryDirectory() as t:
    s=Path(t)/"c.cpp";e=Path(t)/"c";s.write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(s),"-o",str(e)],check=True)
    subprocess.run([str(e)],input=data,text=True,check=True)
```
