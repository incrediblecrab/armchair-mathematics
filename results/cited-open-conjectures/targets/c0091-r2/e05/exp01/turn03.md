```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time, itertools, collections, sys
import networkx as nx
from pysat.solvers import Solver

# Each run is fresh. Generate the census, extract the shores, compute relations,
# and match them in this same run. First complete the batch through parent order 16.
tmp = TemporaryDirectory(prefix="shores-")
D = Path(tmp.name)
t0 = time.monotonic()
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned; using L=uint64_t;
int pc(U x){return __builtin_popcount(x);} int lo(U x){return __builtin_ctz(x);}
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
int idx[65536],signum[4][16];
struct Profile{int m=0,ids[16];} profiles[20736];
void prep(){
 fill(idx,idx+65536,-1);int ns=0;
 for(int x=0;x<65536;x++){bool good=true;
  for(int i=0;i<4;i++)if((x>>(2*i)&3)==(x>>(8+2*i)&3))good=false;
  if(good&&norm(x)==x)idx[x]=ns++;}
 assert(ns==868);
 int port[12],ext[12],q=0;
 for(int c=0;c<4;c++)for(int b=0;b<16;b++)if(pc(b)==2&&!(b>>c&1)){
  port[q]=c;ext[q]=b;signum[c][b]=q++;}
 for(int j=0;j<20736;j++){
  int s[4],p=0;for(int i=3,x=j;i>=0;i--,x/=12)s[i]=x%12;
  for(int i=0;i<4;i++)p=p*4+port[s[i]];
  for(int h=0;h<16;h++){int x=p;for(int i=0;i<4;i++){U b=ext[s[i]];
   x=x*4+lo(h>>i&1?b&(b-1):b);}
   int id=idx[norm(x)];assert(id>=0);profiles[j].ids[profiles[j].m++]=id;}
 }}
struct Step{int na=0,nt=0,a[3],u[3],v[3];};
struct Rel{
 G g;Step step[20];int p[4],u[4],v[4],c[20]{},count=0;
 static int seen[20736],stamp;array<L,14> r{};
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
   for(int z:profiles[j].ids){L bit=1ULL<<(z%64);auto &word=r[z/64];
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
int main(int argc,char**argv){
 prep();int lim=atoi(argv[1]);vector<vector<string>> db(19);db[4]={"C~"};
 int expected[]={1,2,5,19,85,509,4060,41301};
 ofstream out("shores");
 for(int n=6;n<=lim;n+=2){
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
  for(auto&s:db[n]){G g=dec(s);for(auto [a,b]:edges(g)){
   if(g.a[a]&g.a[b])continue;
   G h;h.n=n-2;int map[20],q=0;for(int i=0;i<n;i++)if(i!=a&&i!=b)map[i]=q++;
   for(auto [i,j]:edges(g))if(i!=a&&i!=b&&j!=a&&j!=b)h.add(map[i],map[j]);
   U seen=1,f=1;while(f){U z=0;for(U t=f;t;t&=t-1)z|=h.a[lo(t)];f=z&~seen;seen|=f;}
   if(pc(seen)==h.n)bag.insert(canon(h));
  }}
  int dropped=0;
  for(auto&s:bag){G g=dec(s);int im[7];if(emb(g,0,im,0)){dropped++;continue;}
   Rel r(g);out<<s<<' ';char buf[20];
   for(int i=13;i>=0;i--){snprintf(buf,sizeof buf,"%016llx",(unsigned long long)r.r[i]);out<<buf;}out<<'\n';
  }
  out.flush();cout<<"parent "<<n<<" census "<<db[n].size()<<" shores "<<bag.size()
   <<" FFqbG "<<dropped<<" retained "<<bag.size()-dropped<<endl;
 }
}
'''
(D/"s.cpp").write_text(cpp)
subprocess.run(["g++","-std=c++17","-O3","-march=native","s.cpp","-o","s"],cwd=D,check=True)
subprocess.run(["./s","16"],cwd=D,check=True,timeout=215)
rows = [(s,int(h,16)) for s,h in (l.split() for l in (D/"shores").read_text().splitlines())]
print("relations done in",round(time.monotonic()-t0,2),flush=True)

def canon(w):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in w)
states = sorted({canon(w) for w in itertools.product(range(4),repeat=8)
                 if all(w[i]!=w[i+4] for i in range(4))})
index={w:i for i,w in enumerate(states)}
perms=list(itertools.permutations(range(4)))
maps=[[index[canon(tuple(w[i+4] for i in p)+tuple(w[i] for i in p))]
       for w in states] for p in perms]
def rev(r,j):
    a=0
    while r:
        b=r&-r
        a |= 1<<maps[j][b.bit_length()-1]
        r^=b
    return a
groups=collections.defaultdict(list)
for s,r in rows:
    groups[r].append(s)
mins=[]
buckets=collections.defaultdict(list)
for r in sorted(groups,key=lambda a:(a.bit_count(),a)):
    m=next((m for m in mins if r&m==m),None)
    if m is None:
        m=r
        mins.append(m)
    buckets[m].append(r)
print("distinct ordered relations",len(groups),"minimal",len(mins),
      "smallest,largest",min(r.bit_count() for r in groups),max(r.bit_count() for r in groups),flush=True)
sizes=collections.Counter(ord(s[0])-63 for s,r in rows)
total=24*sum(v*(v+1)//2 if i==j else v*w
             for i,v in sizes.items() for j,w in sizes.items() if i>=j and i+j>=20)
badblocks=[]
low=869
for j,b in enumerate(mins):
    for k in range(24):
        br=rev(b,k)
        for i in range(j+1):
            q=(mins[i]&br).bit_count()
            low=min(low,q)
            if not q: badblocks.append((i,j,k))
print("total labelled joins >=20:",total,"minimum intersection before order filter:",low,
      "oriented empty minimal blocks:",len(badblocks),flush=True)

def witness(g,k):
    n=len(g)
    def x(v,c): return 1+v*k+c
    cnf=[]
    for v in g:
        row=[x(v,c) for c in range(k)]
        cnf.append(row)
        cnf.extend([-a,-b] for a,b in itertools.combinations(row,2))
    for v,u in g.edges():
        cnf.extend([-x(v,c),-x(u,c)] for c in range(k))
    top=n*k
    pair={}
    for v in g:
        nb=sorted(g[v])
        assert len(nb)==3
        cnf.extend([-x(u,c) for u in nb] for c in range(k))
        eq=[]
        for a,b in itertools.combinations(nb,2):
            if (a,b) not in pair:
                top+=1
                pair[a,b]=top
                cnf.extend([-top,-x(a,c),x(b,c)] for c in range(k))
            eq.append(pair[a,b])
        cnf.append(eq)
    cnf.extend([[x(0,0)],[x(next(iter(g[0])),1)]])
    with Solver(name="g4",bootstrap_with=cnf) as sol:
        if not sol.solve(): return None
        model=set(sol.get_model())
    w=[next(c for c in range(k) if x(v,c) in model) for v in range(n)]
    assert all(w[u]!=w[v] for u,v in g.edges())
    assert all(len({w[u] for u in g[v]})==2 for v in g)
    return w

obs=nx.from_graph6_bytes(b"FFqbG")
def hasobs(g):
    return nx.isomorphism.GraphMatcher(g,obs).subgraph_is_monomorphic()
stats=collections.Counter()
cache={}
smallest=None
for i,j,k in badblocks:
    aa,bb=buckets[mins[i]],buckets[mins[j]]
    for ib,rb in enumerate(bb):
        rb1=rev(rb,k)
        for ia,ra in enumerate(aa):
            if i==j and ia>ib or ra&rb1: continue
            for bi,sb in enumerate(groups[rb]):
                for ai,sa in enumerate(groups[ra]):
                    if ra==rb and ai>bi: continue
                    n=ord(sa[0])+ord(sb[0])-126
                    if n<20: continue
                    stats["empty"]+=1
                    if time.monotonic()-t0>279:
                        print("PARTIAL classification",dict(stats),flush=True)
                        sys.exit()
                    for s in (sa,sb):
                        if s not in cache:
                            h=nx.from_graph6_bytes(s.encode())
                            cache[s]=(h,[v for v in h if h.degree(v)==2])
                    a,pa=cache[sa]; b,pb=cache[sb]
                    g=nx.disjoint_union(a,b)
                    g.add_edges_from((pa[h],len(a)+pb[perms[k][h]]) for h in range(4))
                    if hasobs(g):
                        stats["FFqbG across seam"]+=1
                        continue
                    w=witness(g,5)
                    if w is None: w=witness(g,len(g))
                    if w is None:
                        stats["unrestricted UNSAT without FFqbG"]+=1
                        continue
                    assert witness(g,4) is None
                    print("HIT",sa,pa,sb,pb,perms[k],"n",n,"w",w,
                          "relations",hex(ra),hex(rb1),
                          "adj",[sorted(g[v]) for v in range(n)],flush=True)
                    sys.exit()
print("COMPLETE",dict(stats),"seconds",round(time.monotonic()-t0,2),flush=True)
```
