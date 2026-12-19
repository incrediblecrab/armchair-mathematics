```python
from pathlib import Path
from tempfile import mkdtemp
from subprocess import run
from itertools import combinations, permutations, product, chain
from hashlib import sha256
import networkx as nx

expected = "240aa46708130317f0ba836ef85c81e52797a052144e98b37fb9a445125dcaff"
dirs = [p.parent for p in Path(".").glob("q18census_*/cubic18.bin")
        if sha256(p.read_bytes()).hexdigest() == expected]
work = dirs[0].resolve() if dirs else Path(mkdtemp(prefix="q18census_",dir=".")).resolve()
data = work/"cubic18.bin"

# Regenerate the same canonical records if the executor did not retain the last run.
if not data.exists():
    gen = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using P=pair<int,int>;using Ed=vector<P>;using C=array<int,18>;
int pc(int m){return __builtin_popcount(m);}
struct G{
 int n,nb[18][3]{},a[18]{},d[18]{};
 G(int n,const Ed&e):n(n){for(auto [i,j]:e){nb[i][d[i]++]=j;nb[j][d[j]++]=i;a[i]|=1<<j;a[j]|=1<<i;}}
 int rank(const C&s,C&c){C ix{};iota(ix.begin(),ix.begin()+n,0);
 sort(ix.begin(),ix.begin()+n,[&](int i,int j){return s[i]<s[j];});int t=0;
 for(int k=0;k<n;k++){t+=k&&s[ix[k]]!=s[ix[k-1]];c[ix[k]]=t;}return t+1;}
 string rec(C c,int k){while(k<n){C s{};for(int i=0;i<n;i++){
 int t[3];for(int j=0;j<3;j++)t[j]=c[nb[i][j]];sort(t,t+3);
 s[i]=(c[i]<<15)+(t[0]<<10)+(t[1]<<5)+t[2];}
 int q=rank(s,c);if(q==k)break;k=q;}
 if(k==n){string w(3*n,0);for(int i=0;i<n;i++){int t[3];
 for(int j=0;j<3;j++)t[j]=c[nb[i][j]];sort(t,t+3);
 for(int j=0;j<3;j++)w[3*c[i]+j]=t[j];}return w;}
 C cnt{};for(int i=0;i<n;i++)cnt[c[i]]++;
 int x=-1;for(int j=0;j<k;j++)if(cnt[j]>1&&(x<0||cnt[j]<cnt[x]))x=j;
 string best;for(int i=0;i<n;i++)if(c[i]==x){C z=c;z[i]=k;
 string w=rec(z,k+1);if(best.empty()||w<best)best=w;}return best;}
 string key(){C b{},s{},c{};for(int i=0;i<n;i++){b[i]=a[i]|(1<<i);s[i]=8*((a[i]>>i)&1)+pc(a[i]);}
 for(int r=2;r<=4;r++){C o=b;for(int i=0;i<n;i++){
 for(int j:nb[i])b[i]|=o[j];s[i]=s[i]*19+pc(b[i]);}}
 int k=rank(s,c);return rec(c,k);}
};
int main(int argc,char**argv){
 array<set<string>,3> db;Ed K={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};db[0].insert(G(4,K).key());
 for(int n=4;n<18;n+=2){array<set<string>,3> out;
 auto put=[&](Ed&f,int t){out[t].insert(G(n+2,f).key());};
 for(int t=0;t<3;t++)for(auto&key:db[t]){Ed e;for(int i=0;i<n;i++){int loops=0;
 for(int j=0;j<3;j++){int k=key[3*i+j];if(k>i||(k==i&&++loops==1))e.emplace_back(i,k);}}
 G h(n,e);vector<int> tri;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
 if(h.a[i]&(1<<j))for(int k=j+1;k<n;k++)if((h.a[i]&h.a[j])&(1<<k))tri.push_back((1<<i)|(1<<j)|(1<<k));
 if(!t)for(int a=0;a<(int)e.size();a++)for(int b=a+1;b<(int)e.size();b++){
 auto [i,j]=e[a];auto [k,l]=e[b];int x=(1<<i)|(1<<j),y=(1<<k)|(1<<l);if(x&y)continue;
 bool ok=true;for(int z:tri)if((z&x)!=x&&(z&y)!=y){ok=false;break;}if(!ok)continue;
 Ed f=e;f[a]={i,n};f[b]={k,n+1};f.insert(f.end(),{{j,n},{l,n+1},{n,n+1}});put(f,0);}
 if(t!=2)for(int v=0;v<n;v++){if(t==1&&pc(h.a[v])!=2)continue;int p[3]={v,n,n+1},k=0;Ed f;
 for(auto [i,j]:e){if(i==v)f.emplace_back(p[k++],j);else if(j==v)f.emplace_back(i,p[k++]);else f.emplace_back(i,j);}
 f.insert(f.end(),{{v,n},{n,n+1},{n+1,v}});put(f,0);}
 if(n+2==18)continue;for(int b=0;b<(int)e.size();b++){auto [i,j]=e[b];
 if(t==1&&(i==j||count(e.begin(),e.end(),e[b])!=2))continue;
 if(t==2&&i!=j)continue;if(b&&e[b-1]==e[b])continue;Ed f=e;f[b]={i,n};
 f.insert(f.end(),{{j,n+1},{n,n+1},{n,n+1}});put(f,1);
 if(t!=2){Ed g=e;g[b]={i,n};g.insert(g.end(),{{j,n},{n,n+1},{n+1,n+1}});put(g,2);}
 }}db=move(out);}
 assert(db[0].size()==41301);ofstream f(argv[1],ios::binary);for(auto&s:db[0])f.write(s.data(),s.size());
}
'''
    (work/"regen.cpp").write_text(gen)
    run(["g++","-O3","-mpopcnt","-std=c++17",str(work/"regen.cpp"),"-o",str(work/"regen")],check=True)
    run([str(work/"regen"),str(data)],check=True)

assert sha256(data.read_bytes()).hexdigest()==expected
names=("13","14","15","23","24","25","35","45")
mates=(2,5,6,7)
qe=[(i,j) for i,j in combinations(range(8),2) if set(names[i]).isdisjoint(names[j])]
q=nx.Graph(qe)
aut={tuple(mates.index(p[t]) for t in mates)
     for p in nx.algorithms.isomorphism.GraphMatcher(q,q).isomorphisms_iter()}
orders=[(0,1,2,3),(0,2,1,3),(0,3,1,2)]
assert len({tuple(p[i] for i in a) for p in orders for a in aut})==24
qd=dict(nx.all_pairs_shortest_path_length(q))
R=(1,1,2,3)
states=[s for s in product(range(4),repeat=8)
        if all(s[i]!=s[j] or qd[i][j]>R[s[i]] for i,j in combinations(range(8),2))]
reps=[s for s in states if s<tuple(1-x if x<2 else x for x in s)]
assert (len(states),len(reps))==(108,54)
def init(x):
    return "{"+",".join(init(y) if isinstance(y,(list,tuple)) else str(y) for y in x)+"}"
header = (f"const int S[54][8]={init(reps)}, QE[8]={init([sum(1<<j for j in q[i]) for i in range(8)])},"
          f" QD[8][8]={init([[qd[i][j] for j in range(8)] for i in range(8)])},"
          f" order[3][4]={init(orders)}, mate[4]={init(mates)};\n")

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;using L=uint64_t;using M=array<U,4>;
constexpr U A=(1u<<18)-1;constexpr L ALL=(1ull<<54)-1;
const int R[4]={1,1,2,3};
HEADER
int first(U x){return __builtin_ctz(x);}
int idx(L x){return __builtin_ctzll(x);}
L tab[4][48],both[4][4];
int upper[54][4][4];
M qm[54];
void init(){
 for(int s=0;s<54;s++){
  for(int i=0;i<8;i++)qm[s][S[s][i]]|=1u<<(18+i);
  for(int j=0;j<4;j++){
   for(int c=0;c<4;c++){int d=20;
    for(int i=0;i<8;i++)if(S[s][i]==c)d=min(d,QD[i][mate[j]]);
    upper[s][j][c]=R[c]-1-d;
   }
   for(int k=0;k<48;k++){
    int ds[]={k/24,(k/12)%2,(k/4)%3,k%4};
    bool ok=true;for(int c=0;c<4;c++)if(ds[c]<=upper[s][j][c])ok=false;
    if(ok)tab[j][k]|=1ull<<s;
   }
   for(int h=0;h<j;h++)if(S[s][mate[j]]==3&&S[s][mate[h]]==3)both[j][h]|=1ull<<s;
  }
 }
}
struct Balls{U b[4][18];};
void build(Balls&v,const U*g){
 for(int i=0;i<18;i++){v.b[0][i]=1u<<i;v.b[1][i]=g[i]|(1u<<i);}
 for(int r=2;r<=3;r++)for(int i=0;i<18;i++){U u=v.b[r-1][i];
  for(U a=g[i];a;a&=a-1)u|=v.b[r-1][first(a)];v.b[r][i]=u;}
}
bool valid(const M&m,const Balls&v){
 for(int c=0;c<4;c++)for(U a=m[c];a;){int i=first(a);a&=a-1;if(v.b[R[c]][i]&a)return false;}
 return true;
}
bool dfs(const Balls&k,U rem,M d,M&w){
 if(!rem)return true;
 U x=d[0]|d[1],y=d[2]|d[3],u=d[0]&d[1],v=d[2]&d[3];
 if(rem&~(x|y))return false;
 U f=rem&~(u|v|(x&y));if(!f)f=rem&~((u&y)|(v&x));if(!f)f=rem;
 int i=first(f);U bit=1u<<i;
 for(int c=0;c<4;c++)if(d[c]&bit){
  U old=d[c];d[c]&=~k.b[R[c]][i];
  if(dfs(k,rem^bit,d,w)){w[c]|=bit;return true;}d[c]=old;
 }
 return false;
}
struct Cut{
 Balls v;
 int p[4],rem;
 L good[3];
 U full1[3][26];
};
using Edge=array<int,2>;
int signature(const Cut&c,const M&w,int j){
 int v=c.p[j];U b=1u<<v;
 int d2=(w[2]&b)?0:(w[2]&c.v.b[1][v])?1:2;
 int d3=(w[3]&b)?0:(w[3]&c.v.b[1][v])?1:(w[3]&c.v.b[2][v])?2:3;
 return 24*!(w[0]&b)+12*!(w[1]&b)+4*d2+d3;
}
L support(const Cut&c,int h,const int sig[4]){
 L m=c.good[h];for(int j=0;j<4;j++)m&=tab[j][sig[order[h][j]]];return m;
}
// Independent verification for EVERY eliminated selector: uses only the
// actual 26 adjacency rows, without the Q tables, CSP, or cap distance balls.
void verify(const U*adj,const M&w,int s){
 for(int c=0;c<4;c++){U left=w[c]|qm[s][c],seen=0;
  while(left){int i=first(left);left&=left-1;
   if(c<2){assert(!(adj[i]&left));continue;}
   U t=adj[i]|(1u<<i);assert(!(seen&t));
   if(c==3&&left)for(U a=adj[i];a;a&=a-1)t|=adj[first(a)];
   seen|=t;
  }
 }
}
long long cuts=0,certified=0,scored=0,clauses=0,families=0;
int least=109;
bool census(const unsigned char*rec,int base){
 U g[18]={};vector<Edge> edges;
 for(int i=0;i<18;i++)for(int j=0;j<3;j++){int t=rec[3*i+j];assert(t<18&&t!=i);
  g[i]|=1u<<t;if(i<t)edges.push_back({i,t});}
 assert(edges.size()==27);
 Balls plain;build(plain,g);
 vector<Cut> cs;cs.reserve(310);
 for(int a=0;a<27;a++)for(int b=a+1;b<27;b++){
  int i=edges[a][0],j=edges[a][1],k=edges[b][0],l=edges[b][1];
  if(i==k||i==l||j==k||j==l)continue;
  U graph[18];memcpy(graph,g,sizeof g);
  graph[i]^=1u<<j;graph[j]^=1u<<i;graph[k]^=1u<<l;graph[l]^=1u<<k;
  U reached=1,front=1;while(front){U next=0;for(U f=front;f;f&=f-1)next|=graph[first(f)];
   front=next&~reached;reached|=front;}
  if(reached!=A)continue;
  cs.emplace_back();auto&c=cs.back();c.rem=7;build(c.v,graph);
  int vs[]={i,j,k,l};sort(vs,vs+4);copy(vs,vs+4,c.p);
  for(int h=0;h<3;h++){
   auto full=c.full1[h];copy(graph,graph+18,full);for(int t=0;t<8;t++)full[18+t]=QE[t]<<18;
   c.good[h]=ALL;
   for(int u=0;u<4;u++){
    int p=vs[order[h][u]];int q=18+mate[u];full[p]|=1u<<q;full[q]|=1u<<p;
    for(int t=0;t<u;t++)if(graph[p]&(1u<<vs[order[h][t]]))c.good[h]&=~both[u][t];
   }
  }
 }
 cuts+=cs.size();
 for(int z=0;z<(int)cs.size();z++)while(cs[z].rem){
  auto&c=cs[z];int h=first(c.rem);L todo=c.good[h],found=0;scored++;
  // Fully score this selector. Low-colour interchange doubles the count.
  while(todo){
   int s=idx(todo);todo&=todo-1;M d{A,A,A,A},w{};
   for(int u=0;u<4;u++)for(int t=0;t<4;t++)if(upper[s][u][t]>=0)
    d[t]&=~c.v.b[upper[s][u][t]][c.p[order[h][u]]];
   bool universal=dfs(plain,A,d,w);
   if(!universal&&!dfs(c.v,A,d,w))continue;
   assert(valid(w,c.v)&&((w[0]|w[1]|w[2]|w[3])==A));
   int sig[4];for(int u=0;u<4;u++)sig[u]=signature(c,w,u);
   L W=support(c,h,sig);assert(W&(1ull<<s));found|=W;todo&=~W;
   families++;clauses+=__builtin_popcountll(W);
   // Each (w,s) for s in W gives one exact witness-blocking clause. Its
   // failed selectors are determined by distance predicates on the intact
   // join. Evaluate the conjunction of these clauses on all live selectors.
   for(int y=z;y<(int)cs.size();y++){auto&t=cs[y];
    if(!t.rem||(!universal&&!valid(w,t.v)))continue;
    int ts[4];for(int u=0;u<4;u++)ts[u]=signature(t,w,u);
    for(U f=t.rem;f;f&=f-1){int m=first(f);L hits=W&support(t,m,ts);
     if(hits){verify(t.full1[m],w,idx(hits));t.rem^=1<<m;certified++;}
    }
   }
  }
  int score=2*__builtin_popcountll(found);
  if(score<least){least=score;cout<<"scored minimum "<<score<<" base "<<base<<endl;}
  if(!score){
   cout<<"NEGATIVE "<<base<<" CAP";auto a=c.full1[h];
   for(int i=0;i<18;i++)for(int j=i+1;j<18;j++)if(a[i]&(1u<<j))cout<<" "<<i<<":"<<j;
   cout<<" SEAMS";for(int u=0;u<4;u++)cout<<" "<<c.p[order[h][u]]<<":"<<18+mate[u];
   cout<<endl;return false;
  }
  assert(!(c.rem&(1<<h)));
 }
 return true;
}
int main(int argc,char**argv){
 init();ifstream f(argv[1],ios::binary);int a=stoi(argv[2]),b=stoi(argv[3]);double limit=stod(argv[4]);
 f.seekg(54LL*a);auto start=chrono::steady_clock::now();int i=a;
 auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
 for(;i<b;i++){
  unsigned char rec[54];f.read((char*)rec,54);assert(f.gcount()==54);
  if(!census(rec,i))return 0;
  if((i+1)%4096==0)cout<<"prefix through "<<i+1<<" elapsed "<<elapsed()<<endl;
  if(elapsed()>limit){i++;break;}
 }
 assert(3*cuts==certified);
 cout<<"EXHAUSTED ["<<a<<","<<i<<") cap cuts "<<cuts<<" verified joins "<<certified<<" fully scored "<<scored
     <<" cap witness families "<<families<<" clauses "<<clauses<<" scored minimum "<<least<<" seconds "<<elapsed()<<endl;
}
'''.replace("HEADER",header)
(work/"cover.cpp").write_text(src)
exe=work/"cover"
run(["g++","-std=c++17","-O3","-mpopcnt",str(work/"cover.cpp"),"-o",str(exe)],check=True)
print("artifacts",work,flush=True)
result=run([str(exe),str(data),"0","41301","248"],capture_output=True,text=True,timeout=265)
print(result.stdout,result.stderr,flush=True)
result.check_returncode()
neg=next((l for l in result.stdout.splitlines() if l.startswith("NEGATIVE ")),None)
if neg:
    words=neg.split()
    parse=lambda t:tuple(map(int,t.split(":")))
    edges=list(map(parse,words[3:words.index("SEAMS")]+words[words.index("SEAMS")+1:]))
    g=nx.Graph(edges+[(18+i,18+j) for i,j in qe])
    assert len(g)==26 and nx.is_connected(g) and all(d==3 for _,d in g.degree())
    d=dict(nx.all_pairs_shortest_path_length(g))
    graphs=[nx.empty_graph(26),nx.empty_graph(26)]
    for h,r in zip(graphs,(2,3)):
        h.add_edges_from((i,j) for i,j in combinations(range(26),2) if d[i][j]>r)
    cycles=[]; masks=[]; nb=cases=0
    for B in chain([()],nx.enumerate_all_cliques(graphs[1])):
        nb+=1
        left=set(g)-set(B)
        for A in nx.find_cliques(graphs[0].subgraph(left)) if left else [()]:
            cases+=1
            deleted=sum(1<<v for v in chain(A,B))
            if any(not (m&deleted) for m in masks): continue
            c=next(c for c in nx.cycle_basis(g.subgraph(left-set(A))) if len(c)%2)
            assert all(g.has_edge(c[i-1],v) for i,v in enumerate(c))
            cycles.append(c);masks.append(sum(1<<v for v in c))
    print("B choices",nb,"maximal-A cases",cases,"first-disjoint odd-cycle list",cycles)
```
