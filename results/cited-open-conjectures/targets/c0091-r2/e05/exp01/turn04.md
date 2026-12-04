```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time, itertools, collections
import networkx as nx
from pysat.solvers import Solver

tmp = TemporaryDirectory(prefix="join18-")
D = Path(tmp.name)
t0 = time.monotonic()
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned;using L=uint64_t;
using M=array<L,14>;
int pc(U x){return __builtin_popcount(x);} int lo(U x){return __builtin_ctz(x);}
auto starttime=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-starttime).count();}
struct G{
 int n=0;U a[20]{};
 void add(int v,int w){a[v]|=1u<<w;a[w]|=1u<<v;}
 void del(int v,int w){a[v]&=~(1u<<w);a[w]&=~(1u<<v);}
};
G dec(const string&s){G g;g.n=s[0]-63;int k=0;
 for(int j=1;j<g.n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1)g.add(i,j);
 return g;}
string enc(const G&g,const int*p){string s(1+(g.n*(g.n-1)/2+5)/6,63);s[0]+=g.n;
 for(int j=1,k=0;j<g.n;j++)for(int i=0;i<j;i++,k++)
 if(g.a[p[i]]>>p[j]&1)s[1+k/6]+=1<<(5-k%6);return s;}
vector<pair<int,int>> edges(const G&g){vector<pair<int,int>> e;
 for(int i=0;i<g.n;i++)for(U b=g.a[i]&~((2u<<i)-1);b;b&=b-1)e.emplace_back(i,lo(b));
 return e;}
int ranker(int n,L*k,int*c,int*o){iota(o,o+n,0);
 sort(o,o+n,[&](int a,int b){return k[a]<k[b];});
 int j=0;c[o[0]]=0;for(int i=1;i<n;i++){j+=k[o[i]]!=k[o[i-1]];c[o[i]]=j;}return j+1;}
void ir(const G&g,int*c,int q,int*o,string&best){int n=g.n;L k[20];
 while(q<n){
  for(int i=0;i<n;i++){L z=(L)c[i]<<44;
   for(U b=g.a[i];b;b&=b-1)z+=1ULL<<(2*c[lo(b)]);k[i]=z;}
  int r=ranker(n,k,c,o);if(r==q)break;q=r;
 }
 if(q==n){auto s=enc(g,o);if(best.empty()||s<best)best=s;return;}
 int start=-1,sz=n+1;
 for(int i=0,j;i<n;i=j){for(j=i+1;j<n&&c[o[i]]==c[o[j]];j++);
  if(j-i>1&&j-i<sz){sz=j-i;start=i;}}
 for(int j=start;j<start+sz;j++){
  bool twin=false;int v=o[j];for(int i=start;i<j;i++){int u=o[i];
   if(!((g.a[u]^g.a[v])&~((1u<<v)|(1u<<u)))){twin=true;break;}}
  if(twin)continue;
  int d[20],p[20];copy(c,c+n,d);d[v]=q;
  if(q+1==n)for(int i=0;i<n;i++)p[d[i]]=i;
  ir(g,d,q+1,p,best);
 }}
string canon(const G&g){L k[20];int c[20],o[20];string best;
 for(int i=0;i<g.n;i++){U seen=1u<<i,b=seen;L z=pc(g.a[i]);
  while(b){U f=0;int t=0;for(U h=b;h;h&=h-1){U a=g.a[lo(h)];f|=a;t+=pc(a&b);}
   z=z*2053+64*pc(b)+t+1;b=f&~seen;seen|=b;}k[i]=z;}
 int q=ranker(g.n,k,c,o);ir(g,c,q,o,best);return best;}

G obs=dec("FFqbG");
bool emb(const G&g,int d,int*im,U used){
 static const int ord[7]={3,0,1,4,2,5,6};
 if(d==7)return true;int v=ord[d];U b=((1u<<g.n)-1)&~used;
 for(int j=0;j<d;j++)if(obs.a[v]>>ord[j]&1)b&=g.a[im[j]];
 for(;b;b&=b-1){int u=lo(b);if(pc(g.a[u])<pc(obs.a[v]))continue;
  im[d]=u;if(emb(g,d+1,im,used|(1u<<u)))return true;}
 return false;
}
int norm(int x){int names[4]={-1,-1,-1,-1},q=0,r=0;
 for(int j=7;j>=0;j--){int a=x>>(2*j)&3;if(names[a]<0)names[a]=q++;r=r*4+names[a];}
 return r;}
int idx[65536],signum[4][16],mp[24][868],prof[20736][16];
M full;
void prep(){
 fill(idx,idx+65536,-1);int ns=0;vector<int> words;
 for(int x=0;x<65536;x++){bool good=true;
  for(int i=0;i<4;i++)if((x>>(2*i)&3)==(x>>(8+2*i)&3))good=false;
  if(good&&norm(x)==x){idx[x]=ns++;words.push_back(x);}}
 assert(ns==868);for(int i=0;i<868;i++)full[i/64]|=1ULL<<(i%64);
 int pp[4]={0,1,2,3},it=0;
 do{
  for(int i=0;i<868;i++){
   int x=words[i],y=0;
   for(int h:{4,0})for(int j:pp)y=y*4+((x>>(2*(7-j-h)))&3);
   int pos=idx[norm(y)];assert(pos>=0);mp[it][i]=pos;
  }
  it++;
 }while(next_permutation(pp,pp+4));
 int port[12],ext[12],q=0;
 for(int c=0;c<4;c++)for(int b=0;b<16;b++)if(pc(b)==2&&!(b>>c&1)){
  port[q]=c;ext[q]=b;signum[c][b]=q++;}
 for(int j=0;j<20736;j++){
  int s[4],p=0;for(int i=3,x=j;i>=0;i--,x/=12)s[i]=x%12;
  for(int i=0;i<4;i++)p=p*4+port[s[i]];
  for(int h=0;h<16;h++){int x=p;for(int i=0;i<4;i++){U b=ext[s[i]];
   x=x*4+lo(h>>i&1?b&(b-1):b);}
   int id=idx[norm(x)];assert(id>=0);prof[j][h]=id;}
 }}
struct Step{int na=0,nt=0,a[3],u[3],v[3];};
struct Rel{
 G g;Step step[20];int p[4],u[4],v[4],c[20]{},count=0;
 static int seen[20736],stamp;M r{};
 Rel(const G&h):g(h){
  int order[20],at[20],np=0;U used=0;stamp++;
  for(int i=0;i<g.n;i++)if(pc(g.a[i])==2){p[np]=i;u[np]=lo(g.a[i]);v[np]=lo(g.a[i]&(g.a[i]-1));np++;}
  assert(np==4);
  for(int d=0;d<g.n;d++){int best=-1,score=-1;
   for(int i=0;i<g.n;i++)if(!(used>>i&1)){
    int a=pc(g.a[i]&used),t=0,f=0;
    for(U b=g.a[i];b;b&=b-1){U z=g.a[lo(b)];if(pc(z)==3){int k=pc(z&used);t+=(k==2);f+=(k==1);}}
    int s=12*a+18*t+2*f+pc(g.a[i]);if(s>score){best=i;score=s;}}
   order[d]=best;at[best]=d;used|=1u<<best;
  }
  for(int d=0;d<g.n;d++){int i=order[d];auto &s=step[d];
   for(U b=g.a[i];b;b&=b-1){int j=lo(b);if(at[j]<d)s.a[s.na++]=at[j];
    U z=g.a[j]^(1u<<i);if(pc(z)==2){int e=at[lo(z)],f=at[lo(z&(z-1))];
     if(e<d&&f<d){s.u[s.nt]=e;s.v[s.nt++]=f;}}}
  }
  for(int i=0;i<4;i++){p[i]=at[p[i]];u[i]=at[u[i]];v[i]=at[v[i]];}
  dfs(0,0);
 }
 void dfs(int d,int nc){
  if(d==g.n){int j=0;
   for(int i=0;i<4;i++){int a=c[u[i]],b=c[v[i]],z=c[p[i]];
    int mask=a==b?(15^(1<<a)^(1<<z)):((1<<a)|(1<<b));j=j*12+signum[z][mask];}
   if(seen[j]==stamp)return;seen[j]=stamp;
   for(int z:prof[j]){L bit=1ULL<<(z%64);auto &word=r[z/64];
    if(!(word&bit)){word|=bit;count++;}}return;
  }
  auto &s=step[d];U b=(1u<<min(4,nc+1))-1;
  for(int i=0;i<s.na;i++)b&=~(1u<<c[s.a[i]]);
  for(int i=0;i<s.nt;i++){int a=c[s.u[i]],e=c[s.v[i]];
   b&=a==e?15^(1u<<a):(1u<<a)|(1u<<e);}
  for(;b&&count!=868;b&=b-1){int j=lo(b);c[d]=j;dfs(d+1,max(nc,j+1));}
 }
};
int Rel::seen[20736]{},Rel::stamp=0;
map<M,vector<string>> groupmap;
L sizes[19]{};
void census(){
 vector<vector<string>> db(19);db[4]={"C~"};
 int expected[]={1,2,5,19,85,509,4060,41301};
 for(int n=6;n<=18;n+=2){
  unordered_set<string> bag;
  for(auto &s:db[n-2]){G g=dec(s);auto e=edges(g);int u=n-2,v=n-1;
   for(int i=0;i<(int)e.size();i++)for(int j=0;j<i;j++){
    auto [a,b]=e[i];auto [c,d]=e[j];G h=g;h.n=n;
    h.del(a,b);h.del(c,d);h.add(a,u);h.add(b,u);h.add(c,v);h.add(d,v);h.add(u,v);bag.insert(canon(h));}
   for(int a=0;a<g.n;a++){U t=g.a[a];int b=lo(t);t&=t-1;int c=lo(t);G h=g;h.n=n;
    h.del(a,b);h.del(a,c);h.add(u,b);h.add(v,c);h.add(a,u);h.add(a,v);h.add(u,v);bag.insert(canon(h));}
  }
  for(auto&s:db[n-4]){G g=dec(s);for(auto [a,b]:edges(g)){
   G h=g;h.n=n;int i=n-4,j=n-3,k=n-2,l=n-1;
   h.del(a,b);h.add(a,i);h.add(j,b);h.add(k,l);for(int t:{i,j}){h.add(t,k);h.add(t,l);}bag.insert(canon(h));}}
  for(int f=4;2*f<=n-2;f+=2)for(auto&s:db[f])for(auto&t:db[n-2-f]){
   G g=dec(s),q=dec(t);
   for(auto [a,b]:edges(g))for(auto [c,d]:edges(q)){
    G h=g;h.n=n;for(int i=0;i<q.n;i++)h.a[f+i]=q.a[i]<<f;
    h.del(a,b);h.del(f+c,f+d);h.add(a,n-2);h.add(b,n-2);
    h.add(f+c,n-1);h.add(f+d,n-1);h.add(n-2,n-1);bag.insert(canon(h));}}
  db[n].assign(bag.begin(),bag.end());assert(db[n].size()==size_t(expected[(n-4)/2]));
  bag.clear();
  for(auto&s:db[n]){G g=dec(s);auto es=edges(g);for(auto [a,b]:es){
   if(g.a[a]&g.a[b])continue;
   G h;h.n=n-2;int map[20],q=0;for(int i=0;i<n;i++)if(i!=a&&i!=b)map[i]=q++;
   for(auto [i,j]:es)if(i!=a&&i!=b&&j!=a&&j!=b)h.add(map[i],map[j]);
   U seen=1,f=1;while(f){U z=0;for(U t=f;t;t&=t-1)z|=h.a[lo(t)];f=z&~seen;seen|=f;}
   if(pc(seen)==h.n)bag.insert(canon(h));
  }}
  int dropped=0,done=0;
  cout<<"parent "<<n<<" census "<<db[n].size()<<" shores "<<bag.size()<<" time "<<sec()<<endl;
  for(auto&s:bag){G g=dec(s);int im[7];if(emb(g,0,im,0)){dropped++;continue;}
   Rel r(g);groupmap[r.r].push_back(s);done++;
   if(n==18&&done%60000==0)cout<<"order-16 relations "<<done<<" time "<<sec()<<endl;
  }
  sizes[n-2]=done;
  cout<<"retained "<<done<<" dropped "<<dropped<<" distinct relations cumulative "<<groupmap.size()
      <<" time "<<sec()<<endl;
 }
}
int pop(const M&a){int s=0;for(L x:a)s+=__builtin_popcountll(x);return s;}
bool overlaps(const M&a,const M&b){
 for(int i=0;i<14;i++)if(a[i]&b[i])return true;
 return false;
}
struct Group{M r;vector<string> graphs;int sz,mx=0;};
vector<Group> groups;
string hx(const M&m){string s;char b[17];for(int j=13;j>=0;j--){
 snprintf(b,sizeof b,"%016llx",(unsigned long long)m[j]);s+=b;}return s;}
M transform(const M&m,int p,int sz){
 bool inv=sz>434;M r{};if(inv)r=full;
 for(int i=0;i<14;i++)for(L z=m[i]^(inv?full[i]:0);z;z&=z-1){
  int k=mp[p][64*i+__builtin_ctzll(z)];r[k/64]^=1ULL<<(k%64);}
 return r;
}
L zeros=0,zeroorder[33]{};
ofstream zeroout("empty.txt");
void emit(int a,int b,int p,const M&br){
 const auto&A=groups[a].graphs,&B=groups[b].graphs;
 for(int j=0;j<(int)B.size();j++)for(int i=0;i<(int)A.size()&&(a!=b||i<=j);i++){
  int n=A[i][0]+B[j][0]-126;if(n<20)continue;
  zeros++;zeroorder[n]++;
  zeroout<<A[i]<<' '<<B[j]<<' '<<p<<' '<<hx(groups[a].r)<<' '<<hx(br)<<'\n';
 }
}
// A node common mask is the AND of every relation below it, so a hit
// certifies the whole node; all unpruned leaves are tested individually.
struct Node{
 M common=full,uni{};vector<int> ids;int minsz=869,mx=0,minid=0;
 Node *left=nullptr,*right=nullptr;
 Node(vector<int>&& a):ids(move(a)){
  minid=*min_element(ids.begin(),ids.end());
  for(int i:ids){auto &g=groups[i];minsz=min(minsz,g.sz);mx=max(mx,g.mx);
   for(int j=0;j<14;j++){common[j]&=g.r[j];uni[j]|=g.r[j];}}
 }
 void split(){
  int n=ids.size(),k=min(40,n),counts[868]{};
  for(int j=0;j<k;j++){const M&r=groups[ids[((L)j*n+n/2)/k]].r;
   for(int w=0;w<14;w++)for(L z=r[w]&~common[w];z;z&=z-1)counts[64*w+__builtin_ctzll(z)]++;}
  int bit=-1,score=10000;
  for(int w=0;w<14;w++)for(L z=uni[w]^common[w];z;z&=z-1){
   int i=w*64+__builtin_ctzll(z),s=abs(10*counts[i]-8*k);
   if(s<score){score=s;bit=i;}}
  assert(bit>=0);vector<int>a,b;
  for(int i:ids)(groups[i].r[bit/64]>>(bit%64)&1?a:b).push_back(i);
  assert(!a.empty()&&!b.empty());vector<int>().swap(ids);
  left=new Node(move(a));right=new Node(move(b));
 }
 void visit(const M&r,int b,int p){
  auto &B=groups[b];
  if(minid>b||minsz+B.sz>868||mx+B.mx<20||overlaps(common,r))return;
  if(!left&&ids.size()<=12){
   for(int a:ids)if(a<=b&&groups[a].sz+B.sz<=868&&groups[a].mx+B.mx>=20&&!overlaps(groups[a].r,r))
    emit(a,b,p,r);
   return;
  }
  if(!left)split();left->visit(r,b,p);right->visit(r,b,p);
 }
};
int main(){
 prep();census();
 vector<int> bins[14];
 int least=869,most=-1;
 for(auto&kv:groupmap){
  Group g;g.r=kv.first;g.sz=pop(g.r);g.graphs=move(kv.second);
  for(auto&s:g.graphs)g.mx=max(g.mx,s[0]-63);
  least=min(least,g.sz);most=max(most,g.sz);bins[g.sz/64].push_back(groups.size());
  groups.push_back(move(g));
 }groupmap.clear();
 vector<Node*> roots;for(auto&v:bins)if(!v.empty())roots.push_back(new Node(move(v)));
 L total=0;for(int i=4;i<=16;i+=2)for(int j=4;j<=i;j+=2)if(i+j>=20)
  total+=24*(i==j?sizes[i]*(sizes[i]+1)/2:sizes[i]*sizes[j]);
 cout<<"JOINS "<<total<<" RELS "<<groups.size()<<" RANGE "<<least<<" "<<most<<endl;
 for(int p=0;p<24;p++){
  for(int b=0;b<(int)groups.size();b++){auto&g=groups[b];auto r=transform(g.r,p,g.sz);
   for(Node*t:roots)t->visit(r,b,p);}
  zeroout.flush();if((p+1)%4==0)cout<<"bijections "<<p+1<<" cumulative empty "<<zeros<<" time "<<sec()<<endl;
 }
 cout<<"EMPTY "<<zeros<<" by order";for(int n=20;n<=32;n+=2)cout<<" "<<n<<":"<<zeroorder[n];
 cout<<endl;
}
'''
(D/"s.cpp").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","-march=native","s.cpp","-o","s"],cwd=D,check=True)
try:
    subprocess.run(["./s"],cwd=D,check=True,timeout=281)
except subprocess.TimeoutExpired:
    print("C++ time limit; completed milestones above",flush=True)
    raise SystemExit
print("C++ finished after",round(time.monotonic()-t0,2),flush=True)

def solve(g,k):
    n=len(g)
    cnf=[]
    if k==n:
        eq={t:i+1 for i,t in enumerate(itertools.combinations(range(n),2))}
        def e(a,b): return eq[min(a,b),max(a,b)]
        for a,b,c in itertools.combinations(range(n),3):
            u,v,w=e(a,b),e(a,c),e(b,c)
            cnf.extend(([-u,-v,w],[-u,v,-w],[u,-v,-w]))
        for a,b in g.edges(): cnf.append([-e(a,b)])
        for v in g:
            pairs=[e(a,b) for a,b in itertools.combinations(g[v],2)]
            cnf.append(pairs)
            cnf.append([-x for x in pairs])
    else:
        def x(v,c): return 1+v*k+c
        for v in g:
            row=[x(v,c) for c in range(k)]
            cnf.append(row)
            cnf.extend([-a,-b] for a,b in itertools.combinations(row,2))
        for a,b in g.edges():
            cnf.extend([-x(a,c),-x(b,c)] for c in range(k))
        top=n*k
        pair={}
        for v in g:
            nb=sorted(g[v])
            cnf.extend([-x(u,c) for u in nb] for c in range(k))
            eqs=[]
            for a,b in itertools.combinations(nb,2):
                if (a,b) not in pair:
                    top+=1
                    pair[a,b]=top
                    cnf.extend([-top,-x(a,c),x(b,c)] for c in range(k))
                eqs.append(pair[a,b])
            cnf.append(eqs)
        cnf.extend([[x(0,0)],[x(next(iter(g[0])),1)]])
    with Solver(name="g4",bootstrap_with=cnf) as s:
        if not s.solve():return None
        model=set(s.get_model())
    if k==n:
        w=[min([v]+[u for u in range(v) if e(u,v) in model]) for v in range(n)]
    else:
        w=[next(c for c in range(k) if x(v,c) in model) for v in range(n)]
    assert all(w[a]!=w[b] for a,b in g.edges())
    assert all(len({w[u] for u in g[v]})==2 for v in g)
    return w

perms=list(itertools.permutations(range(4)))
obs=nx.from_graph6_bytes(b"FFqbG")
stats=collections.Counter()
with (D/"empty.txt").open() as f:
    for line in f:
        sa,sb,p,ra,rb=line.split()
        assert int(ra,16)&int(rb,16)==0
        a,b=[nx.from_graph6_bytes(s.encode()) for s in (sa,sb)]
        pa,pb=[sorted(v for v in h if h.degree(v)==2) for h in (a,b)]
        g=nx.disjoint_union(a,b)
        perm=perms[int(p)]
        g.add_edges_from((pa[i],len(a)+pb[perm[i]]) for i in range(4))
        assert nx.is_connected(g) and all(d==3 for _,d in g.degree())
        w=solve(g,5)
        if w is None:w=solve(g,len(g))
        if w is not None:
            assert solve(g,4) is None
            print("HIT",sa,pa,sb,pb,perm,"palette",len(set(w)),"w",w,
                  "adj",[sorted(g[v]) for v in range(len(g))],
                  "relations",ra,rb,flush=True)
            raise SystemExit
        hasobs=nx.isomorphism.GraphMatcher(g,obs).subgraph_is_monomorphic()
        stats[(len(g),hasobs)]+=1
print("COMPLETE unrestrictedly infeasible by (order, contains FFqbG):",dict(stats),
      "elapsed",round(time.monotonic()-t0,2),flush=True)
```
