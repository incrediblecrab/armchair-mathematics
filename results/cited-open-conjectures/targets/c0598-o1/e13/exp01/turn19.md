```python
from itertools import combinations, permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import networkx as nx

# Fix the *entire* territory R outside the closed neighborhoods of two
# square vertices. There is no bound on the number of vertices outside R.
# Test all orders 4 and 5. All six remaining global cases require every
# proper nonempty square mask; mask 15 is optional throughout.
def square(d):
    return [sum(1<<j for j in range(4) if j!=i and
                ((i-j)%2 or d&(1 if i%2==0 else 2))) for i in range(4)]

def autos(A):
    return [p for p in permutations(range(len(A))) if all(
        ((A[i]>>j)^(A[p[i]]>>p[j]))&1==0 for i,j in combinations(range(len(A)),2))]

def has_hole(A):
    for k in range(4,len(A)+1):
        for P in permutations(range(len(A)),k):
            if P[0]!=min(P) or P[1]>P[-1]: continue
            if all(bool(A[u]>>v&1)==(j-i in (1,k-1))
                   for i,u in enumerate(P) for j,v in enumerate(P) if i<j): return True
    return False

def p6(A):
    def go(v,m,l):
        if l==6:return True
        return any(go(w,m|A[v]|(1<<w),l+1) for w in range(len(A)) if A[v]&~m&(1<<w))
    return any(go(v,1<<v,1) for v in range(len(A)))

jobs=[]
for n in (4,5):
    for g in nx.graph_atlas_g():
        if len(g)!=n:continue
        A=[sum(1<<j for j in g[i]) for i in range(n)]
        if not has_hole(A):continue
        aut=autos(A)
        for d in (0,1,3):
            sq=square(d); sa=autos(sq)
            for i,j in combinations(range(4),2):
                orbit={tuple(sorted((p[i],p[j]))) for p in sa}
                if (i,j)!=min(orbit):continue
                sw=any(p[i]==j and p[j]==i for p in sa)
                for colors in product((1,2,3),repeat=n):
                    if len(set(colors))<3:continue
                    alts=[tuple(colors[p[u]] for u in range(n)) for p in aut]
                    if sw:alts += [tuple(3 if x==3 else 3-x for x in v) for v in alts]
                    if colors!=min(alts):continue
                    H=[sq[v]&((1<<v)-1) for v in range(4)]
                    H += [(int(bool(c&1))<<i)|(int(bool(c&2))<<j)|((a&((1<<v)-1))<<4)
                          for v,(a,c) in enumerate(zip(A,colors))]
                    B=H.copy()
                    for z,h in enumerate(H):
                        for u in range(z):
                            if h>>u&1:B[u]|=1<<z
                    if not p6(B):jobs.append((n,d,i,j,H))
print("nonisomorphic marked residual roots after P6 and hole tests:",
      {n:sum(t[0]==n for t in jobs) for n in (4,5)},flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <memory>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using U=uint64_t;using I=vector<int>;using V=vector<U>;using M=vector<V>;
using C=array<int,3>;using R=vector<pair<C,int>>;using Clock=chrono::steady_clock;
int ct(U z){return __builtin_ctzll(z);}int bc(U z){return __builtin_popcountll(z);}
int sz(const V&z){int k=0;for(U s:z)k+=bc(s);return k;}
void put(V&z,int i){z[i/64]|=U(1)<<(i%64);}
void del(V&z,int i){z[i/64]&=~(U(1)<<(i%64));}
int has(const V&z,int i){return (z[i/64]>>(i%64))&1;}
I el(const V&z){I a;for(int b=0;b<(int)z.size();b++)for(U s=z[b];s;s&=s-1)a.push_back(b*64+ct(s));return a;}
void join(V&x,const V&y){for(int j=0;j<(int)x.size();j++)x[j]|=y[j];}
void cap(V&x,const V&y){for(int j=0;j<(int)x.size();j++)x[j]&=y[j];}
I adj(I h){for(int j=h.size()-1;j>=0;j--)for(int s=h[j]&((1<<j)-1);s;s&=s-1)h[ct(s)]|=1<<j;return h;}
long long paths(const I&a,int v,int ban,int depth){if(depth==6)return 1;long long t=0;
 for(int s=a[v]&~ban;s;s&=s-1){int u=ct(s);t+=paths(a,u,ban|a[v]|(1<<u),depth+1);}return t;}
I F5[1024];vector<C>F4[64];
void tables(){
 I p={0,1,2,3,4,5};
 do{int pos[6];for(int i=0;i<6;i++)pos[p[i]]=i;
  auto edge=[&](int i,int j){return abs(pos[i]-pos[j])==1;};
  for(int n:{4,5}){int g=0,b=0,x=0,y=0;
   for(int i=0;i<n;i++){for(int j=i+1;j<n;j++,b++)if(edge(i,j))g|=1<<b;
    if(edge(i,n))x|=1<<i;if(n==4&&edge(i,5))y|=1<<i;}
   if(n==5)F5[g].push_back(x);else F4[g].push_back({x,y,edge(4,5)});}
 }while(next_permutation(p.begin(),p.end()));
 for(auto &q:F5){sort(q.begin(),q.end());q.erase(unique(q.begin(),q.end()),q.end());}
 for(auto &q:F4){sort(q.begin(),q.end());q.erase(unique(q.begin(),q.end()),q.end());}
}
int sig(const I&a,const I&v){int s=0,b=0;for(int i=0;i<(int)v.size();i++)for(int j=i+1;j<(int)v.size();j++,b++)if(a[v[i]]>>v[j]&1)s|=1<<b;return s;}
struct Bound{M W;V allow;};
struct Choice{V z;int d,priority;};
long long probes=0,nodes=0,local=0;
struct Arena{
 I h,a,T,origin,base,idx;int n,guard,nv,w,low;
 vector<C>cop;vector<I>moves;M E,D;Bound init;
 int ix(C c)const{return idx[(c[0]*n+c[1])*n+c[2]];}
 Arena(I H,int gg,const Arena*par=nullptr,const Bound*old=nullptr,int mark=-1):h(H),a(adj(h)),n(h.size()),guard(gg),low((1<<n)-1){
  for(int i=0;i<n;i++)origin.push_back(par&&i==n-1?mark:i);
  if(par){
   for(int e:{0,1})for(int v=par->n;v<par->nv;v++)if(has(old->allow,v)&&has(e?par->E[mark]:par->D[mark],v)){
    T.push_back(par->T[v-par->n]|(e<<(n-1)));origin.push_back(v);}
  }else{
   vector<pair<int,int>> bans;
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int l=k+1;l<n;l++)for(int m=l+1;m<n;m++){
    I v={i,j,k,l,m};int mask=(1<<i)|(1<<j)|(1<<k)|(1<<l)|(1<<m);
    for(int p:F5[sig(a,v)]){int s=0;for(int b=0;b<5;b++)if(p>>b&1)s|=1<<v[b];bans.push_back({mask,s});}}
   for(int s=1;s<=low;s++){
    if(!(s&guard))continue;
    bool ok=true;for(auto [m,v]:bans)if((s&m)==v){ok=false;break;}if(ok)T.push_back(s);}
  }
  nv=n+T.size();w=(nv+63)/64;E.assign(nv,V(w));D=E;init.allow.resize(w);
  for(int i=0;i<nv;i++){put(init.allow,i);for(int j=0;j<nv;j++){
   if(i<n||j<n){
    int u=min(i,j),v=max(i,j);
    bool edge=v<n?bool(a[u]>>v&1):bool(T[v-n]>>u&1);
    if(i==j||edge)put(E[i],j);if(i==j||!edge)put(D[i],j);
   }else{
    if(!par||has(par->E[origin[i]],origin[j]))put(E[i],j);
    if(!par||has(par->D[origin[i]],origin[j]))put(D[i],j);
   }
  }}
  for(int l=par?n-1:3;l<n;l++)for(int i=0;i<l;i++)for(int j=i+1;j<l;j++)for(int k=j+1;k<l;k++){
   auto &F=F4[sig(a,{i,j,k,l})];if(F.empty())continue;
   array<I,16>L;array<V,16>Q;for(auto&v:Q)v.resize(w);
   for(int u=n;u<nv;u++){int v=T[u-n],p=(v>>i&1)+2*(v>>j&1)+4*(v>>k&1)+8*(v>>l&1);
    L[p].push_back(u);put(Q[p],u);}
   for(auto [x,y,e]:F)for(int u:L[x])for(int b=0;b<w;b++)(e?E:D)[u][b]&=~Q[y][b];
  }
  for(int v=n;v<nv;v++)if(!has(E[v],v)||!has(D[v],v))abort();
  idx.resize(n*n*n);
  for(int i=0;i<n;i++)for(int j=i;j<n;j++)for(int k=j;k<n;k++){
   C c={i,j,k};int id=cop.size();cop.push_back(c);do{idx[(c[0]*n+c[1])*n+c[2]]=id;}while(next_permutation(c.begin(),c.end()));}
  I seen(cop.size(),-1);
  for(int c=0;c<(int)cop.size();c++){
   auto[i,j,k]=cop[c];I m;
   for(int p=a[i]|(1<<i);p;p&=p-1)for(int q=a[j]|(1<<j);q;q&=q-1)for(int s=a[k]|(1<<k);s;s&=s-1){
    int d=ix({ct(p),ct(q),ct(s)});if(seen[d]!=c){seen[d]=c;m.push_back(d);}}
   moves.push_back(move(m));V z=init.allow;
   for(int b=0;b<w;b++)z[b]&=~(E[i][b]|E[j][b]|E[k][b]);init.W.push_back(move(z));
  }
  if(par)for(int c=0;c<(int)par->cop.size();c++){
   int d=ix(par->cop[c]);base.push_back(d);V&z=init.W[d];
   for(int v:el(z))if(!has(old->W[c],origin[v]))del(z,v);}
 }
 bool solve(Bound&s,const R&r,vector<Choice>*choices=nullptr){
  auto&W=s.W;auto&allow=s.allow;
  int nc=cop.size();vector<pair<int,int>>req;I known(nc);
  for(auto[c,v]:r){req.push_back({ix(c),v});known[ix(c)]|=1<<v;}
  M dom(nc,V(w));
  for(;;){
   for(auto&z:W)cap(z,allow);
   for(;;){
    for(auto[c,v]:req)if(!has(W[c],v))return false;
    for(int c=0;c<nc;c++){
     auto&f=dom[c];fill(f.begin(),f.end(),0);bool alive=false;
     for(int b=0;b<w;b++)for(U z=W[c][b];z;z&=z-1){join(f,E[b*64+ct(z)]);alive=true;}
     if(!alive)return false;}
    bool ch=false;
    for(int c=0;c<nc;c++)for(int b=0;b<w;b++){U y=W[c][b];for(int d:moves[c]){if(!y)break;y&=dom[d][b];}
     ch|=y!=W[c][b];W[c][b]=y;}
    if(!ch)break;
   }
   set<V> needs;
   for(int q=1;q<15;q++){
    bool got=false;for(int v=4;v<n;v++)if((h[v]&15)==q)got=true;if(got)continue;
    V z(w);for(int v=n;v<nv;v++)if((T[v-n]&15)==q&&has(allow,v))put(z,v);
    if(!sz(z))return false;needs.insert(move(z));}
   for(auto&z:W)if(!(z[0]&low))needs.insert(z);
   for(auto[c,v]:req)for(int d:moves[c])if(!(W[d][0]&E[v][0]&low)){
    V z=W[d];cap(z,E[v]);needs.insert(move(z));}
   vector<V> ac(needs.begin(),needs.end());
   sort(ac.begin(),ac.end(),[](auto&x,auto&y){return sz(x)<sz(y);});
   bool removed=false;
   for(int v=n;v<nv;v++)if(has(allow,v))for(auto&z:ac){
    bool ok=false;for(int b=0;b<w;b++)if(z[b]&(E[v][b]|D[v][b])){ok=true;break;}
    if(!ok){del(allow,v);removed=true;break;}}
   if(removed)continue;
   if(choices){
    choices->clear();
    for(auto[c,v]:req)for(int d:moves[c])if(!(known[d]&E[v][0])){
     V z=W[d];cap(z,E[v]);choices->push_back({move(z),d,0});}
    for(int d=0;d<nc;d++)if(!known[d])choices->push_back({W[d],d,1});
    for(auto&z:ac)choices->push_back({z,-1,2});
   }
   return true;
  }
 }
 void project(V&u,const V&z)const{for(int b=0;b<w;b++)for(U m=z[b];m;m&=m-1)put(u,origin[64*b+ct(m)]);}
 bool concrete(){
  I z;for(C c:cop){int s=0;for(int v:c)s|=a[v]|(1<<v);z.push_back(low&~s);}
  I totals;for(;;){I dm(z.size());int t=0;
   for(int c=0;c<(int)z.size();c++){if(!z[c])return false;t+=bc(z[c]);for(int q=z[c];q;q&=q-1){int v=ct(q);dm[c]|=a[v]|(1<<v);}}
   totals.push_back(t);bool ch=false;
   for(int c=0;c<(int)z.size();c++){int y=z[c];for(int d:moves[c]){if(!y)break;y&=dm[d];}ch|=y!=z[c];z[c]=y;}
   if(ch)continue;int mn=999;for(int q:z)mn=min(mn,bc(q));
   long long cnt=0;for(int i=0;i<n;i++)cnt+=paths(a,i,1<<i,1);
   if(cnt||!mn)abort();cout<<"COUNTEREXAMPLE rows";for(int q:h)cout<<" "<<q;
   cout<<" P6="<<cnt<<" three-cop round totals";for(int j:totals)cout<<" "<<j;cout<<" min fiber="<<mn<<endl;return true;
  }
 }
};
Clock::time_point stop;
struct Branch{shared_ptr<Arena>b;Bound s;R r;};
enum St{CLOSED,DEPTH,TIME,CANDIDATE};
St dfs(shared_ptr<Arena>B,Bound s,const R&r,int depth,int level){
 if(Clock::now()>=stop)return TIME;++nodes;
 vector<Choice>Q;if(!B->solve(s,r,&Q)){++local;return CLOSED;}
 if(B->concrete())return CANDIDATE;
 if(!depth||B->n>=17)return DEPTH;
 sort(Q.begin(),Q.end(),[&](auto&x,auto&y){
  return make_tuple(sz(x.z),x.priority,bc(x.z[0]&B->low),x.d,x.z)<make_tuple(sz(y.z),y.priority,bc(y.z[0]&B->low),y.d,y.z);});
 int used=0;set<pair<int,V>> seen;vector<Branch>best;
 for(auto&ch:Q){
  if(used>=(level==0?14:level<=2?7:2)||(used&&sz(ch.z)>sz(Q[0].z)+2))break;
  V z=ch.z;cap(z,ch.d<0?s.allow:s.W[ch.d]);
  if(!seen.insert({ch.d,z}).second)continue;++used;
  Bound u={M(s.W.size(),V(B->w)),V(B->w)};vector<Branch> live;
  for(int v:el(z)){
   if(Clock::now()>=stop)return TIME;++probes;
   R rr=r;if(ch.d>=0)rr.push_back({B->cop[ch.d],min(v,B->n)});
   shared_ptr<Arena>b=B;Bound t;
   if(v<B->n)t=s;else{I h=B->h;h.push_back(B->T[v-B->n]);b=make_shared<Arena>(h,B->guard,B.get(),&s,v);t=b->init;}
   if(!b->solve(t,rr))continue;
   if(v<B->n){join(u.allow,t.allow);for(int c=0;c<(int)t.W.size();c++)join(u.W[c],t.W[c]);}
   else{b->project(u.allow,t.allow);for(int c=0;c<(int)s.W.size();c++)b->project(u.W[c],t.W[b->base[c]]);}
   live.push_back({move(b),move(t),move(rr)});
  }
  if(live.empty())return CLOSED;
  if(best.empty()||live.size()<best.size())best=move(live);
  if(u.W!=s.W||u.allow!=s.allow){s=move(u);if(!B->solve(s,r))return CLOSED;}
 }
 if(best.empty())abort();
 for(auto&b:best){
  if(b.b==B){cap(b.s.allow,s.allow);for(int c=0;c<(int)s.W.size();c++)cap(b.s.W[c],s.W[c]);}
  else{
   if(!has(s.allow,b.b->origin[B->n]))continue;
   for(int v=b.b->n;v<b.b->nv;v++)if(!has(s.allow,b.b->origin[v]))del(b.s.allow,v);
   for(int c=0;c<(int)s.W.size();c++){auto&z=b.s.W[b.b->base[c]];for(int v:el(z))if(!has(s.W[c],b.b->origin[v]))del(z,v);}
  }
  St st=dfs(b.b,move(b.s),b.r,depth-1,level+1);if(st!=CLOSED)return st;
 }
 return CLOSED;
}
struct Job{int n,d,i,j;I h;int status=-1;};
int main(){
 tables();int nj;cin>>nj;vector<Job> jobs(nj);for(auto&j:jobs){cin>>j.n>>j.d>>j.i>>j.j;j.h.resize(4+j.n);for(int&v:j.h)cin>>v;}
 auto end=Clock::now()+chrono::seconds(239);
 for(int n:{4,5}){
  auto now=Clock::now(),deadline=n==4?min(end,now+chrono::seconds(92)):end;
  for(int pass=0;pass<2;pass++){
   vector<Job*>todo;for(auto&j:jobs)if(j.n==n&&j.status!=CLOSED)todo.push_back(&j);
   for(int k=0;k<(int)todo.size();k++){
    auto&j=*todo[k];now=Clock::now();if(now>=deadline)break;
    long long rem=chrono::duration_cast<chrono::milliseconds>(deadline-now).count();
    auto budget=pass?max(2LL,rem/(int(todo.size())-k)):max(3LL,min(1300LL,rem/(2*(int(todo.size())-k))));
    stop=min(deadline,now+chrono::milliseconds(budget));auto b=make_shared<Arena>(j.h,15^(1<<j.i)^(1<<j.j));
    j.status=dfs(b,b->init,{},pass?16:9,0);if(j.status==CANDIDATE)return 0;
   }
  }
  map<tuple<int,int,int>,array<int,4>>count;I first;
  for(auto&j:jobs)if(j.n==n){count[{j.d,j.i,j.j}][j.status<0?3:j.status]++;if(j.status!=CLOSED&&first.empty())first=j.h;}
  for(auto &[key,c]:count){auto[d,i,j]=key;cout<<"residual="<<n<<" diagonal="<<d<<" free colors="<<i<<j
   <<" closed="<<c[0]<<" depth="<<c[1]<<" time="<<c[2]<<" unvisited="<<c[3]<<endl;}
  cout<<"first unresolved rows for residual "<<n<<":";for(int v:first)cout<<" "<<v;cout<<endl;
 }
 cout<<"recursive nodes="<<nodes<<" child probes="<<probes<<" direct recursive losses="<<local<<endl;
}
'''
data=[str(len(jobs))]+[" ".join(map(str,(n,d,i,j,*h))) for n,d,i,j,h in jobs]
with TemporaryDirectory() as td:
    p=Path(td)
    (p/'res.cpp').write_text(src)
    subprocess.run(['c++','-O3','-std=c++17',str(p/'res.cpp'),'-o',str(p/'res')],check=True)
    subprocess.run([str(p/'res')],input="\n".join(data),text=True,check=True)
```
