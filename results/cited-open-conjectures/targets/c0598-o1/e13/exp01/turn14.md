```python
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# The 21 palette/structure cases not closed in turn 13. A palette is
# exact; its eleven bits index the nonsingleton square masks in order.
front = [
 (0,0,1207),(0,0,1215),(1,3,255),(0,0,1279),(0,0,1471),
 (0,3,511),(1,1,1903),(1,3,511),(0,0,1023),(0,0,1535),
 (0,3,1023),(0,3,1919),(1,1,1535),(1,1,2015),(1,3,1023),
 (1,3,1535),(0,0,2047),(0,3,2047),(1,0,2047),(1,1,2047),(1,3,2047)]
no = {
 0:[(52,56),(20,120),(20,24,40),(20,120,40),(52,56,56),(20,24,104),
    (52,56,104),(20,120,120),(52,56,184),(20,120,248)],
 3:[(52,56),(20,120),(52,56,56),(52,88,56),(20,24,104),(52,56,104),
    (52,88,104),(20,120,104),(20,24,120),(20,120,120),(52,56,184),(20,120,248)]}
seeds=[(1,d,(52,120)) for d in range(4)]+[(0,d,s) for d,L in no.items() for s in L]
multi=[s for s in range(1,16) if s.bit_count()>1]
cat={s:1<<i for i,s in enumerate(multi)}

def ori(d,P):
    def edge(i,j):
        return bool((i-j)%2 or (d & (1 if i%2==0 else 2)))
    out=set()
    for pi in permutations(range(4)):
        if not all(edge(pi[i],pi[(i+1)%4]) for i in range(4)): continue
        dd=int(edge(pi[0],pi[2]))+2*int(edge(pi[1],pi[3]))
        q=sum(cat[sum(1<<j for j in range(4) if s>>pi[j]&1)] for s in multi if P&cat[s])
        out.add((dd,q))
    return sorted(out)

data=[str(len(seeds))]
for rain,d,s in seeds:
    h=(0,1,2+(d&1),5+(d&2),1,18)+s
    data.append(" ".join(map(str,(rain,d,len(h),*h))))
data.append(str(len(front)))
for rain,d,p in front:
    o=ori(d,p)
    data.append(" ".join(map(str,(rain,d,p,len(o),*(j for a in o for j in a)))))

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <memory>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using U=uint64_t;using V=vector<U>;using I=vector<int>;using Mat=vector<V>;
using C=array<int,3>;using R=vector<pair<C,int>>;using Clock=chrono::steady_clock;
int wt(int z){return __builtin_popcount((unsigned)z);}
int ct(U z){return __builtin_ctzll(z);}
int sz(const V&z){int c=0;for(U u:z)c+=__builtin_popcountll(u);return c;}
void put(V&z,int v){z[v>>6]|=U(1)<<(v&63);}
void del(V&z,int v){z[v>>6]&=~(U(1)<<(v&63));}
bool has(const V&z,int v){return (z[v>>6]>>(v&63))&1;}
I elems(const V&z){I out;for(int b=0;b<(int)z.size();b++)for(U s=z[b];s;s&=s-1)out.push_back(64*b+ct(s));return out;}
C om(int i){C c;int j=0;for(int v=0;v<4;v++)if(v!=i)c[j++]=v;return c;}
I adj(const I&h){I a=h;for(int j=0;j<(int)h.size();j++)for(int s=h[j];s;s&=s-1)a[ct(s)]|=1<<j;return a;}
int cat[16];I f5[1024];vector<array<int,3>> f4[64];
void tables(){
 int b=0;for(int s=1;s<16;s++)if(wt(s)>1)cat[s]=1<<(b++);
 I p={0,1,2,3,4,5};
 do{
  int pos[6];for(int i=0;i<6;i++)pos[p[i]]=i;
  auto edge=[&](int i,int j){return abs(pos[i]-pos[j])==1;};
  for(int n:{4,5}){int g=0,b=0,x=0,y=0;
   for(int i=0;i<n;i++){for(int j=i+1;j<n;j++,b++)if(edge(i,j))g|=1<<b;
    if(edge(i,n))x|=1<<i;if(n==4&&edge(i,5))y|=1<<i;}
   if(n==5)f5[g].push_back(x);else f4[g].push_back({x,y,edge(4,5)});
  }
 }while(next_permutation(p.begin(),p.end()));
 for(auto &q:f5){sort(q.begin(),q.end());q.erase(unique(q.begin(),q.end()),q.end());}
 for(auto &q:f4){sort(q.begin(),q.end());q.erase(unique(q.begin(),q.end()),q.end());}
}
int sig(const I&a,const I&vs){int s=0,b=0;for(int i=0;i<(int)vs.size();i++)for(int j=i+1;j<(int)vs.size();j++,b++)if(a[vs[i]]>>vs[j]&1)s|=1<<b;return s;}
long long pc(const I&a,int v,int ban,int depth){if(depth==6)return 1;long long t=0;for(int s=a[v]&~ban;s;s&=s-1){int w=ct(s);t+=pc(a,w,ban|a[v]|(1<<w),depth+1);}return t;}
struct S{Mat W;V allow;};
long long probes=0,merged=0,dead=0,nodes=0;
struct A{
 I h,a,T,origin,base;int n,P,t,nv,w,low;
 Mat N,non,safe;vector<C> cop;vector<I> M;I idx;
 int ix(C c)const{return idx[(c[0]*n+c[1])*n+c[2]];}
 A(I H,int pal,const A*par=nullptr,const S* bounds=nullptr,int mark=-1):h(H),a(adj(h)),n(h.size()),P(pal),low((1<<n)-1){
  for(int i=0;i<n;i++)origin.push_back(par&&i==n-1?mark:i);
  if(par){
   for(int b:{0,1})for(int j=0;j<par->t;j++){
    int u=par->n+j,s=par->T[j];if(!has(bounds->allow,u))continue;
    if(has(b?par->N[mark]:par->non[mark],u)){T.push_back(s|(b<<(n-1)));origin.push_back(u);}
   }
  }else{
   vector<pair<int,int>> bans;
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int l=k+1;l<n;l++)for(int m=l+1;m<n;m++){
    I v={i,j,k,l,m};int mask=(1<<i)|(1<<j)|(1<<k)|(1<<l)|(1<<m);
    for(int p:f5[sig(a,v)]){int s=0;for(int b=0;b<5;b++)if(p>>b&1)s|=1<<v[b];bans.push_back({mask,s});}
   }
   for(int s=1;s<=low;s++){
    if(!(s&15)||(cat[s&15]&&!(P&cat[s&15])))continue;bool ok=true;
    for(auto [m,v]:bans)if((s&m)==v){ok=false;break;}if(ok)T.push_back(s);
   }
  }
  t=T.size();nv=n+t;w=(nv+63)/64;N.assign(nv,V(w));non.assign(nv,V(w));
  for(int i=0;i<n;i++){put(N[i],i);for(int s=a[i];s;s&=s-1)put(N[i],ct(s));}
  for(int i=0;i<t;i++){int v=n+i;for(int s=T[i];s;s&=s-1){int u=ct(s);put(N[v],u);put(N[u],v);}
   for(int u=n;u<nv;u++){
    if(!par||has(par->N[origin[v]],origin[u]))put(N[v],u);
    if(!par||has(par->non[origin[v]],origin[u]))put(non[v],u);
   }
  }
  for(int l=par?n-1:3;l<n;l++)for(int i=0;i<l;i++)for(int j=i+1;j<l;j++)for(int k=j+1;k<l;k++){
   I s={i,j,k,l};auto& F=f4[sig(a,s)];if(F.empty())continue;
   array<I,16>L;array<V,16>Q;for(auto&v:Q)v.resize(w);
   for(int b=0;b<t;b++){int v=T[b],p=(v>>i&1)+2*(v>>j&1)+4*(v>>k&1)+8*(v>>l&1);
    put(Q[p],n+b);L[p].push_back(n+b);}
   for(auto [x,y,e]:F)if(!L[y].empty())for(int u:L[x]){
    V&v=e?N[u]:non[u];for(int b=0;b<w;b++)v[b]&=~Q[y][b];
   }
  }
  for(int v=n;v<nv;v++)if(!has(N[v],v)||!has(non[v],v))abort();
  idx.resize(n*n*n);
  for(int i=0;i<n;i++)for(int j=i;j<n;j++)for(int k=j;k<n;k++){
   C c={i,j,k};int id=cop.size();cop.push_back(c);
   do{idx[(c[0]*n+c[1])*n+c[2]]=id;}while(next_permutation(c.begin(),c.end()));
  }
  I seen(cop.size(),-1);
  for(int c=0;c<(int)cop.size();c++){
   auto [i,j,k]=cop[c];I moves;
   for(int p=a[i]|(1<<i);p;p&=p-1)for(int q=a[j]|(1<<j);q;q&=q-1)for(int s=a[k]|(1<<k);s;s&=s-1){
    int d=ix({ct(p),ct(q),ct(s)});if(seen[d]!=c){seen[d]=c;moves.push_back(d);}
   }
   M.push_back(move(moves));V z(w,~U(0));if(nv%64)z.back()=(U(1)<<(nv%64))-1;
   for(int b=0;b<w;b++)z[b]&=~(N[i][b]|N[j][b]|N[k][b]);safe.push_back(move(z));
  }
  if(par)for(C c:par->cop)base.push_back(ix(c));
 }
 S start(const S*p=nullptr){
  V allow(w);for(int i=0;i<nv;i++)put(allow,i);S s={safe,move(allow)};
  if(p)for(int c=0;c<(int)base.size();c++){
   V&z=s.W[base[c]];for(int b=0;b<w;b++)for(U m=z[b];m;m&=m-1){
    int v=64*b+ct(m);if(!has(p->W[c],origin[v]))del(z,v);}
  }
  return s;
 }
 void project(V&u,const V&z)const{
  for(int b=0;b<w;b++)for(U m=z[b];m;m&=m-1)put(u,origin[64*b+ct(m)]);
 }
 bool solve(S&s,const R&r,bool nr,vector<V>*needs=nullptr){
  Mat&W=s.W;V&allow=s.allow;int nc=W.size();vector<pair<int,int>> req;
  for(auto [c,v]:r)req.push_back({ix(c),v});
  if(nr){array<I,4>L;for(auto [c,v]:r)for(int i=0;i<4;i++)if(c==om(i))L[i].push_back(v);
   for(int o=0;o<4;o++){C c=om(o);V&f=W[ix(c)];
    for(int i:L[c[0]])for(int j:L[c[1]])if(a[i]>>j&1)for(int k:L[c[2]])if((a[i]>>k&1)&&(a[j]>>k&1))
     for(int b=0;b<w;b++)f[b]&=~(N[i][b]&N[j][b]&N[k][b]);
   }
  }
  Mat u(nc,V(w));
  for(;;){
   for(auto&z:W)for(int b=0;b<w;b++)z[b]&=allow[b];
   for(;;){
    for(auto [c,v]:req)if(!has(W[c],v))return false;
    for(int c=0;c<nc;c++){
     auto &f=u[c];fill(f.begin(),f.end(),0);bool alive=false;
     for(int b=0;b<w;b++)for(U m=W[c][b];m;m&=m-1){
      alive=true;auto &z=N[64*b+ct(m)];for(int j=0;j<w;j++)f[j]|=z[j];}
     if(!alive)return false;
    }
    bool ch=false;
    for(int c=0;c<nc;c++)for(int b=0;b<w;b++){U y=W[c][b];
     for(int d:M[c]){if(!y)break;y&=u[d][b];}ch|=y!=W[c][b];W[c][b]=y;}
    if(!ch)break;
   }
   set<V> sets;
   for(int q=1;q<16;q++)if(P&cat[q]){
    bool got=false;for(int v=4;v<n;v++)if((h[v]&15)==q)got=true;if(got)continue;
    V z(w);for(int j=0;j<t;j++)if((T[j]&15)==q&&has(allow,n+j))put(z,n+j);
    if(!sz(z))return false;sets.insert(move(z));
   }
   for(auto&z:W)if(!(z[0]&low))sets.insert(z);
   for(auto [c,v]:req)for(int d:M[c]){
    if(W[d][0]&N[v][0]&low)continue;
    V z=W[d];for(int b=0;b<w;b++)z[b]&=N[v][b];sets.insert(move(z));
   }
   vector<V> ac(sets.begin(),sets.end());
   sort(ac.begin(),ac.end(),[](auto&a,auto&b){return sz(a)<sz(b);});
   bool removed=false;
   for(int v=n;v<nv;v++)if(has(allow,v))for(auto&z:ac){
    bool ok=false;for(int b=0;b<w;b++)if(z[b]&(N[v][b]|non[v][b])){ok=true;break;}
    if(!ok){del(allow,v);removed=true;break;}
   }
   if(!removed){if(needs)*needs=move(ac);return true;}
  }
 }
 vector<I> actual(){
  I z;for(auto&f:safe)z.push_back(int(f[0]&low));vector<I> hist;
  for(;;){hist.push_back(z);I dom(z.size());
   for(int c=0;c<(int)z.size();c++)for(int s=z[c];s;s&=s-1){int v=ct(s);dom[c]|=a[v]|(1<<v);}
   bool ch=false;for(int c=0;c<(int)z.size();c++){
    int y=z[c];for(int d:M[c]){if(!y)break;y&=dom[d];}ch|=z[c]!=y;z[c]=y;}
   if(!ch)return hist;
  }
 }
};
struct Choice{int count,prio,old,d;V opts;};
struct Branch{shared_ptr<A>b;S s;R r;};
enum Status{CLOSED,DEPTH,BUDGET,CANDIDATE};
Clock::time_point stop;
Status dfs(shared_ptr<A>B,S s,const R&r,bool nr,int depth,int level){
 if(Clock::now()>=stop)return BUDGET;
 ++nodes;vector<V> needs;
 if(!B->solve(s,r,nr,&needs))return CLOSED;
 auto hist=B->actual();
 if(hist.back()[0]){
  long long p6=0;for(int i=0;i<B->n;i++)p6+=pc(B->a,i,1<<i,1);
  int mn=999;for(int u:hist.back())mn=min(mn,wt(u));if(p6||!mn)abort();
  printf("CANDIDATE rows");for(int u:B->h)printf(" %d",u);
  printf("; oriented P6=%lld; unrestricted three-cop round totals",p6);
  for(auto &z:hist){int k=0;for(int u:z)k+=wt(u);printf(" %d",k);}printf("; minimum fiber=%d\n",mn);fflush(stdout);return CANDIDATE;
 }
 if(!depth||B->n>=17)return DEPTH;
 I known(B->cop.size());
 for(auto[c,v]:r)known[B->ix(c)]|=1<<v;
 vector<Choice> Q;
 auto add=[&](int d,V z,int prio){
  int count=sz(z);if(!count)abort();
  int old=wt(int(z[0]&B->low));
  Q.push_back({count,prio,old,d,move(z)});
 };
 for(auto[c,v]:r){
  int ci=B->ix(c),rank=0;while(hist[rank][ci]>>v&1)++rank;if(!rank)abort();
  for(int d:B->M[ci]){
   if(known[d]&B->N[v][0])continue;
   V z=s.W[d];for(int b=0;b<B->w;b++)z[b]&=B->N[v][b];
   add(d,move(z),!(hist[rank-1][d]&(B->a[v]|(1<<v)))?0:1);
  }
 }
 for(int d=0;d<(int)s.W.size();d++)if(!known[d])add(d,s.W[d],2);
 for(auto &z:needs)add(-1,z,3);
 sort(Q.begin(),Q.end(),[](auto&a,auto&b){return tie(a.count,a.prio,a.old,a.opts,a.d)<tie(b.count,b.prio,b.old,b.opts,b.d);});
 if(Q.empty())abort();
 vector<Branch> best;set<pair<int,V>> seen;
 int ng=0,limit=level==0?10:level<3?5:2;
 for(auto&choice:Q){
  if(ng>=limit||(ng&&choice.count>min(8,Q[0].count+2)))break;
  int d=choice.d;
  V z=choice.opts;if(d>=0)for(int b=0;b<B->w;b++)z[b]&=s.W[d][b];else for(int b=0;b<B->w;b++)z[b]&=s.allow[b];
  if(!seen.insert({d,z}).second)continue;
  ++ng;
  S joined={Mat(s.W.size(),V(B->w)),V(B->w)};vector<Branch> live;
  for(int v:elems(z)){
   if(Clock::now()>=stop)return BUDGET;
   ++probes;R rr=r;if(d>=0)rr.push_back({B->cop[d],min(v,B->n)});
   shared_ptr<A>b=B;S cs;
   if(v<B->n){cs=s;}
   else{I h=B->h;h.push_back(B->T[v-B->n]);b=make_shared<A>(h,B->P,B.get(),&s,v);cs=b->start(&s);}
   if(!b->solve(cs,rr,nr)){++dead;continue;}
   if(v<B->n){
    for(int j=0;j<B->w;j++)joined.allow[j]|=cs.allow[j];
    for(int c=0;c<(int)s.W.size();c++)for(int j=0;j<B->w;j++)joined.W[c][j]|=cs.W[c][j];
   }else{
    b->project(joined.allow,cs.allow);
    for(int c=0;c<(int)s.W.size();c++)b->project(joined.W[c],cs.W[b->base[c]]);
   }
   live.push_back({move(b),move(cs),move(rr)});
  }
  if(live.empty())return CLOSED;
  if(best.empty()||live.size()<best.size())best=move(live);
  // Every completion belongs to at least one live branch. Consequently
  // any state missing in their projected UNION is impossible in the parent.
  if(joined.W!=s.W||joined.allow!=s.allow){
   for(int c=0;c<(int)s.W.size();c++)for(int j=0;j<B->w;j++){
    if(joined.W[c][j]&~s.W[c][j])abort();
    merged+=__builtin_popcountll(s.W[c][j]&~joined.W[c][j]);
   }
   s=move(joined);if(!B->solve(s,r,nr))return CLOSED;
  }
  if(best.size()==1&&level>=3)break;
 }
 for(auto &ch:best){
  // A later disjunction may have strengthened the parent bounds.
  if(ch.b==B){
   for(int j=0;j<B->w;j++)ch.s.allow[j]&=s.allow[j];
   for(int c=0;c<(int)s.W.size();c++)for(int j=0;j<B->w;j++)ch.s.W[c][j]&=s.W[c][j];
  }else{
   if(!has(s.allow,ch.b->origin[B->n]))continue;
   for(int v=ch.b->n;v<ch.b->nv;v++)if(!has(s.allow,ch.b->origin[v]))del(ch.s.allow,v);
   for(int c=0;c<(int)s.W.size();c++){
    V&z=ch.s.W[ch.b->base[c]];
    for(int j=0;j<ch.b->w;j++)for(U m=z[j];m;m&=m-1){
     int v=64*j+ct(m);if(!has(s.W[c],ch.b->origin[v]))del(z,v);}
   }
  }
  Status st=dfs(ch.b,move(ch.s),ch.r,nr,depth-1,level+1);
  if(st!=CLOSED)return st;
 }
 return CLOSED;
}
struct Root{int rain,d;I h;R req;};
int main(){
 tables();int nroot;cin>>nroot;vector<Root> roots(nroot);
 for(auto&r:roots){int n;cin>>r.rain>>r.d>>n;r.h.resize(n);
  for(int&u:r.h)cin>>u;for(int i=4;i<n;i++)r.req.push_back({om(ct(r.h[i]&15)),i});}
 int nj;cin>>nj;auto end=Clock::now()+chrono::seconds(239);int closed=0,open=0;
 for(int k=0;k<nj;k++){
  int rain,d,P,n;cin>>rain>>d>>P>>n;vector<pair<int,int>> ori(n);for(auto &[dd,q]:ori)cin>>dd>>q;
  auto now=Clock::now();auto timeleft=chrono::duration_cast<chrono::milliseconds>(end-now).count();
  auto budget=max(0LL,min(18000LL,(long long)timeleft/(nj-k)));stop=now+chrono::milliseconds(budget);
  struct Item{int q,dd,weight;I ids;};vector<Item> choices;
  for(auto [dd,q]:ori){Item a={q,dd,0,{}};
   for(int i=0;i<nroot;i++)if(roots[i].rain==rain&&roots[i].d==dd){
    A b(roots[i].h,q);S s=b.start();if(!b.solve(s,roots[i].req,!rain))continue;
    a.ids.push_back(i);for(auto&z:s.W)a.weight+=sz(z);}
   choices.push_back(move(a));
  }
  sort(choices.begin(),choices.end(),[](auto&a,auto&b){return make_tuple(a.ids.size(),a.weight,a.q)<make_tuple(b.ids.size(),b.weight,b.q);});
  long long p0=probes,n0=nodes,m0=merged;Status out=DEPTH;int attempted=0;I prefix;
  for(auto &o:choices){
   out=CLOSED;int first=-1;
   for(int i:o.ids){
    ++attempted;auto b=make_shared<A>(roots[i].h,o.q);S s=b->start();
    out=dfs(b,move(s),roots[i].req,!rain,12,0);
    if(out!=CLOSED){first=i;break;}
   }
   if(first>=0)prefix=roots[first].h;
   if(out!=DEPTH)break;
  }
  if(out==CANDIDATE)return 0;
  if(out==CLOSED)++closed;else ++open;
  printf("rainbow=%d diagonal=%d palette=%d status=%s root-attempts=%d recursive=%lld probes=%lld eliminated-by-union=%lld",
   rain,d,P,vector<const char*>{"CLOSED","DEPTH","BUDGET","CANDIDATE"}[out],attempted,nodes-n0,probes-p0,merged-m0);
  if(out!=CLOSED){printf(" last-open-root=");for(int u:prefix)printf("%d,",u);}puts("");fflush(stdout);
 }
 printf("frontier cases closed=%d unresolved=%d; total recursive=%lld child-probes=%lld probe-losses=%lld projected state deletions=%lld\n",closed,open,nodes,probes,dead,merged);
}
'''
with TemporaryDirectory() as td:
    p=Path(td)
    (p/'exp.cpp').write_text(src)
    subprocess.run(['c++','-std=c++17','-O3',str(p/'exp.cpp'),'-o',str(p/'exp')],check=True)
    subprocess.run([str(p/'exp')],input="\n".join(data),text=True,check=True)
```
