```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, ast

# Eliminate the large width-five tables from the persistent antichain:
# work at even orders and sandwich a width-six rung between opening and
# reducing steps. Count rungs globally first; allow unbounded order throughout.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <map>
#include <memory>
#include <numeric>
#include <string>
#include <sys/resource.h>
#include <unordered_map>
#include <vector>
using namespace std;
using B=uint64_t; using V=vector<B>; using P=array<int,10>;
using Clock=chrono::steady_clock;
Clock::time_point start;
double sec(){return chrono::duration<double>(Clock::now()-start).count();}
long rss(){rusage u{};getrusage(RUSAGE_SELF,&u);return u.ru_maxrss/1024;}
int pop(B x){return __builtin_popcountll(x);}
int card(const V&a){int n=0;for(auto x:a)n+=pop(x);return n;}
template<class Fn>void each(const V&a,Fn fn){
 for(int i=0;i<(int)a.size();i++)for(B z=a[i];z;z&=z-1)fn(i*64+__builtin_ctzll(z));
}
void put(V&a,int i){a[i/64]|=B(1)<<(i%64);}
bool minusv(V&a,const V&b){B z=0;for(int i=0;i<(int)a.size();i++)z|=(a[i]&=~b[i]);return z;}
void mergev(V&a,const V&b){for(int i=0;i<(int)a.size();i++)a[i]|=b[i];}
vector<int> owners(string s){vector<int> o;for(int i=0;i<(int)s.size();i++)
 for(int j=0;j<s[i]-48;j++)o.push_back(i);return o;}
struct Layout{string t;vector<int> ord;};
Layout layout(string s,int mask){
 auto o=owners(s);vector<vector<int>> g(s.size()+1);
 for(int j=0;j<(int)o.size();j++)if(!(mask>>j&1))g[o[j]].push_back(j);
 for(int j=0;j<3-pop(mask);j++)g.back().push_back(-1-j);
 stable_sort(g.begin(),g.end(),[](auto&a,auto&b){return a.size()<b.size();});
 Layout r;for(auto&a:g)if(a.size()){
 r.t+=char(48+a.size());r.ord.insert(r.ord.end(),a.begin(),a.end());}return r;
}
struct Rel{vector<int> off{0},v;V active;int dest;
 V image(const V&a) const{
  V b((dest+63)/64);for(int i=0;i<(int)a.size();i++)
   for(B z=a[i]&active[i];z;z&=z-1){
    int j=64*i+__builtin_ctzll(z);for(int l=off[j];l<off[j+1];l++)put(b,v[l]);}
  return b;
 }
};
struct Op{string s,t;vector<int> ord,I,path;bool rung;unique_ptr<Rel> rel[2];
 const Rel& get(bool four);
};
struct Ent{V f,u;int card,w1,w2;};
B hashv(const V&f){
 B h=0x9e3779b97f4a7c15ULL;for(B x:f){h^=x+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);}
 return h;
}
struct Shape{
 string s;vector<int> o;int w,n4=0;vector<P> p;unordered_map<B,int> ix;
 vector<vector<int>> perms;vector<Op> op,rung;
 deque<Ent> db;vector<vector<int>> buckets;unordered_multimap<B,int> hashes;
 int inserts=0;bool opsready=false;
 B key(const P&a){B v=0;for(int i=0;i<2*w;i++)v=(v<<4)|a[i];return v;}
 int id(P a){int h=0,d[16]={};for(int i=0;i<2*w;i++){int x=a[i];if(!d[x])d[x]=++h;a[i]=d[x]-1;}
 return ix.at(key(a));}
 int hi(const P&a){return w?*max_element(a.begin(),a.begin()+2*w):-1;}
 void gen(P&a,int i,int h){
  if(i==w){p.push_back(a);return;}
  for(int x=0;x<=h;x++){
   if(i && o[i]==o[i-1] && x!=a[2*i-2])continue;
   int m=max(h,x+1);for(int y=0;y<=m;y++)if(x!=y){
    a[2*i]=x;a[2*i+1]=y;gen(a,i+1,max(m,y+1));}
  }
 }
 Shape(string t):s(t),o(owners(s)),w(o.size()){
  assert(w<=5);P a{};gen(a,0,0);
  sort(p.begin(),p.end(),[&](auto&a,auto&b){return hi(a)!=hi(b)?hi(a)<hi(b):a<b;});
  for(int i=0;i<(int)p.size();i++){ix[key(p[i])]=i;n4+=hi(p[i])<4;}
  buckets.resize(n4+1);
 }
 int findf(const V&f,B h){
  auto g=hashes.equal_range(h);
  for(auto it=g.first;it!=g.second;++it)if(db[it->second].f==f)return it->second;
  return -1;
 }
 void add(const V&f,const V&u){
  B h=hashv(f);int k=findf(f,h);if(k>=0){mergev(db[k].u,u);return;}
  int b=n4,w1=0,w2=0,n1=-1,n2=-1;
  each(f,[&](int j){if(b==n4 || buckets[j].size()<buckets[b].size())b=j;});
  for(int j=0;j<(int)f.size();j++){int n=pop(f[j]);if(n>n1){n2=n1;w2=w1;n1=n;w1=j;}
   else if(n>n2){n2=n;w2=j;}}
  int z=db.size();buckets[b].push_back(z);hashes.emplace(h,z);db.push_back({f,u,card(f),w1,w2});
 }
 void makesym(){
  if(!perms.empty())return;vector<int> q(w);iota(q.begin(),q.end(),0);
  do{
   bool ok=true;for(int i=0;i<w;i++)for(int j=0;j<i;j++)
    if((o[i]==o[j])!=(o[q[i]]==o[q[j]]))ok=false;
   if(!ok)continue;vector<int> v;
   for(auto&a:p){P b{};for(int j=0;j<w;j++)for(int e=0;e<2;e++)b[2*j+e]=a[2*q[j]+e];
    v.push_back(id(b));}perms.push_back(move(v));
  }while(next_permutation(q.begin(),q.end()));
 }
 bool admit(const V&f,V&u){
  int eq=findf(f,hashv(f));if(eq>=0 && !minusv(u,db[eq].u))return false;
  int n=card(f);bool left=true;
  auto visit=[&](int b){for(int k:buckets[b]){
   auto&e=db[k];if(e.card>=n && (e.card!=n || k!=eq))continue;
   if(k==eq || (e.f[e.w1]&~f[e.w1]) || (e.f[e.w2]&~f[e.w2]))continue;
   bool sub=true;for(int j=0;j<(int)f.size();j++)if(e.f[j]&~f[j]){sub=false;break;}
   if(sub && !minusv(u,e.u)){left=false;return;}
  }};
  visit(n4);if(left)each(f,[&](int j){if(left)visit(j);});
  if(!left)return false;
  makesym();add(f,u);
  for(int z=1;z<(int)perms.size();z++){auto&q=perms[z];V a(f.size()),b(u.size());
   each(f,[&](int i){put(a,q[i]);});each(u,[&](int i){put(b,q[i]);});add(a,b);}
  return true;
 }
};
map<string,Shape> shapes;
Shape& S(string s){return shapes.try_emplace(s,s).first->second;}
bool two(int a,int b,int c){return (a==b)+(a==c)+(b==c)==1;}
const Rel& Op::get(bool four){
 if(rel[four])return *rel[four];rel[four]=make_unique<Rel>();
 auto&r=*rel[four];auto&a=S(s);auto&b=S(t);int n=four?a.n4:a.p.size();
 r.active.resize((n+63)/64);r.dest=four?b.n4:b.p.size();
 for(int i=0;i<n;i++){
  auto&p=a.p[i];int ends[2][2]={};
  auto emit=[&](){P v{};for(int j=0;j<b.w;j++)for(int e=0;e<2;e++){
    int k=ord[j];v[2*j+e]=k>=0?p[2*k+e]:ends[-1-k][e];}
   int z=b.id(v);assert(z<r.dest);
   for(int j=r.off.back();j<(int)r.v.size();j++)if(r.v[j]==z)return;
   r.v.push_back(z);
  };
  auto lim=[&](int h){return four?min(4,h+1):h+1;};
  int h=a.hi(p)+1,u=p[2*I[0]],x=p[2*I[0]+1];
  ends[0][0]=ends[1][0]=x;
  if(rung){
   int v=p[2*I[1]],y=p[2*I[1]+1];ends[1][0]=y;
   if(x!=y)for(int e=0;e<lim(h);e++)if(e!=x && two(u,y,e)){
    ends[0][1]=e;for(int f=0;f<lim(max(h,e+1));f++)if(f!=y && two(v,x,f)){
      ends[1][1]=f;emit();}}
  }else{
   bool ok=true;for(int j:I)if(p[2*j+1]!=x)ok=false;
   if(ok && I.size()==1){for(int v=0;v<lim(h);v++)if(v!=u && v!=x){
     ends[0][1]=u;ends[1][1]=v;emit();ends[0][1]=v;ends[1][1]=u;emit();
     ends[1][1]=v;emit();}}
   else if(ok && I.size()==2){int v=p[2*I[1]];
    for(int e=0;e<lim(h);e++)if(e!=x && two(u,v,e)){ends[0][1]=e;emit();}}
   else if(ok && I.size()==3 && two(u,p[2*I[1]],p[2*I[2]]))emit();
  }
  if((int)r.v.size()>r.off.back())put(r.active,i);r.off.push_back(r.v.size());
 }
 return r;
}
void ops(Shape&a){
 if(a.opsready)return;a.opsready=true;
 for(int m=1;m<(1<<a.w);m++){
  int k=pop(m);if(k>3 || a.w+3-2*k>5)continue;vector<int>I;int own=0;
  for(int i=0;i<a.w;i++)if(m>>i&1){I.push_back(i);own|=1<<a.o[i];}
  if(pop(own)!=k)continue;auto l=layout(a.s,m);
  a.op.push_back({a.s,l.t,l.ord,I,{m},false});
 }
 if(a.w==5)for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
  auto a1=layout(a.s,1<<i);int m=0;
  for(int l=0;l<6;l++)if(a1.ord[l]==j || a1.ord[l]==-1)m|=1<<l;
  assert(pop(m)==2);auto a2=layout(a1.t,m);
  for(int &l:a2.ord)l=l<0?-2:(a1.ord[l]<0?-1:a1.ord[l]);
  a.rung.push_back({a.s,a2.t,a2.ord,{i,j},{1<<i,m},true});
 }
}
struct Node{Shape*a;V f,u;int parent;vector<int> path;};
deque<Node> bank;unsigned long long closures=0,attempt=0,zero=0,runops=0;
void hit(int par,vector<int> path){
 vector<vector<int>> seq{path};while(par>=0){auto&n=bank[par];seq.push_back(n.path);par=n.parent;}
 reverse(seq.begin(),seq.end());vector<vector<int>>g(1);string s="3";vector<int>ports={0,0,0};
 for(auto&ps:seq)for(int m:ps){int n=g.size();g.emplace_back();
  for(int j=0;j<(int)ports.size();j++)if(m>>j&1){g[n].push_back(ports[j]);g[ports[j]].push_back(n);}
  auto l=layout(s,m);vector<int>p;for(int i:l.ord)p.push_back(i<0?n:ports[i]);ports=p;s=l.t;}
 assert(ports.empty());printf("HIT [");for(auto&a:g){sort(a.begin(),a.end());
 assert(a.size()==3 && a[0]!=a[1] && a[1]!=a[2]);printf("(%d,%d,%d),",a[0],a[1],a[2]);}puts("]");exit(0);
}
void finish(Shape&a,const V&f,const V&u,int par,const vector<int>&prefix){
 ops(a);for(auto&b:a.op){
  attempt++;V v=b.get(false).image(u);if(!card(v))continue;
  V g=b.get(true).image(f);auto&t=S(b.t);
  if(!t.w){closures++;if(card(g))continue;auto path=prefix;path.push_back(b.path[0]);hit(par,path);}
  if(!card(g))zero++;
  if(t.admit(g,v)){auto path=prefix;path.push_back(b.path[0]);bank.push_back({&t,move(g),move(v),par,move(path)});}
 }
}
void expand(int parent,bool special){
 auto&n=bank[parent];auto&a=*n.a;ops(a);
 for(auto&m:a.op){
  auto&t=S(m.t);if(special && t.w!=5)continue;
  V u=m.get(false).image(n.u);if(!card(u))continue;V f=m.get(true).image(n.f);
  if(!special){finish(t,f,u,parent,m.path);continue;}
  ops(t);for(auto&r:t.rung){
   runops++;V v=r.get(false).image(u);if(!card(v))continue;V g=r.get(true).image(f);
   finish(S(r.t),g,v,parent,{m.path[0],r.path[0],r.path[1]});
  }
 }
}
int phase=-1;
void budget(const char*op,int z,int end){
 if(sec()<242 && rss()<670)return;
 printf("BUDGET phase %d subphase %s processed index %d / %d; retained %zu closure attempts with witness %llu open-empty %llu rung images %llu final steps %llu elapsed %.2f RSS %ld\n",
 phase,op,z,end,bank.size(),closures,zero,runops,attempt,sec(),rss());exit(0);
}
int main(){
 setvbuf(stdout,nullptr,_IOLBF,0);start=Clock::now();
 auto&r=S("3");ops(r);auto&m=r.op.front();assert(m.path[0]==1);
 V f((r.n4+63)/64),u((r.p.size()+63)/64);
 for(int i=0;i<(int)r.p.size();i++){auto&p=r.p[i];if(two(p[1],p[3],p[5])){put(f,i);put(u,i);}}
 assert(card(f)==3);f=m.get(true).image(f);u=m.get(false).image(u);
 auto&t=S(m.t);assert(t.admit(f,u));bank.push_back({&t,f,u,-1,{1}});
 int prev=0,last=0;
 for(phase=0;;phase++){
  int seed=bank.size();
  if(phase)for(int z=prev;z<last;z++){
   if(!(z%16))budget("new-rung",z,last);expand(z,true);}
  int i=phase?seed:0,mark=bank.size();
  printf("phase %d ordinary closure starts: fresh seeds %d prior %d t=%.2f\n",phase,mark-i,i,sec());
  for(;i<(int)bank.size();i++){if(!(i%16))budget("ordinary",i,bank.size());expand(i,false);}
  int keys=0;for(auto&kv:shapes)keys+=kv.second.db.size();
  printf("SATURATED <=%d isolated width-six rungs: retained %zu (+%d), keys %d, witness closures %llu open-empty %llu rung images %llu final steps %llu t=%.2f RSS=%ld\n",
   phase,bank.size(),int(bank.size())-(phase?seed:0),keys,closures,zero,runops,attempt,sec(),rss());
  if(phase && seed==(int)bank.size()){
   puts("FIXPOINT arbitrary isolated rungs, at most one rung per width-five excursion");return 0;}
  prev=phase?seed:0;last=bank.size();
 }
}
'''
def verify(adj):
    n = len(adj)
    assert all(len(set(a)) == 3 and i not in a and all(i in adj[j] for j in a)
               for i, a in enumerate(adj))
    def solve(cap):
        c = [-1]*n
        levels = [0]*(n+1)
        def dfs(i, h):
            levels[i] += 1
            if i == n:
                return tuple(c)
            for x in range(min(h+1,cap)):
                if any(c[j] == x for j in adj[i]):
                    continue
                c[i] = x
                if all(len({c[j] for j in adj[v]} - {-1}) <= 2 and
                       (-1 in {c[j] for j in adj[v]} or len({c[j] for j in adj[v]}) == 2)
                       for v in adj[i]):
                    answer = dfs(i+1, max(h,x+1))
                    if answer is not None:
                        return answer
                c[i] = -1
            return None
        return dfs(0,0), levels
    bad, levels = solve(4)
    assert bad is None
    good, _ = solve(n)
    assert good and all(good[i] not in {good[j] for j in a} and len({good[j] for j in a}) == 2
                        for i,a in enumerate(adj))
    print("verified unrestricted colouring",good,"four DFS levels",levels)
with TemporaryDirectory(prefix="isolated_rungs_") as tmp:
    p = Path(tmp)
    (p/"engine.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"engine.cpp"),"-o",str(p/"engine")],check=True)
    job = subprocess.Popen([str(p/"engine")],stdout=subprocess.PIPE,text=True)
    for line in job.stdout:
        print(line,end="",flush=True)
        if line.startswith("HIT "):
            verify(ast.literal_eval(line[4:]))
    assert job.wait() == 0
```
