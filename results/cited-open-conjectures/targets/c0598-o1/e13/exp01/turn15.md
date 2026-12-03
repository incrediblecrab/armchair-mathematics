```python
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# The ten still-open cases. In each, test the exact exterior square alphabet.
front=[(0,0,1023),(0,0,1535),(0,3,1023),(1,1,1535),(1,3,1023),
       (0,0,2047),(0,3,2047),(1,0,2047),(1,1,2047),(1,3,2047)]
no={0:[(52,56),(20,120),(20,24,40),(20,120,40),(52,56,56),(20,24,104),
       (52,56,104),(20,120,120),(52,56,184),(20,120,248)],
    3:[(52,56),(20,120),(52,56,56),(52,88,56),(20,24,104),(52,56,104),
       (52,88,104),(20,120,104),(20,24,120),(20,120,120),(52,56,184),(20,120,248)]}
multi=[s for s in range(1,16) if s.bit_count()>1]
cat={s:1<<i for i,s in enumerate(multi)}
data=[str(len(front))]
for rain,d,P in front:
    def edge(i,j):
        return bool((i-j)%2 or d&(1 if i%2==0 else 2))
    orient=set()
    for pi in permutations(range(4)):
        if not all(edge(pi[i],pi[(i+1)%4]) for i in range(4)): continue
        dd=int(edge(pi[0],pi[2]))+2*int(edge(pi[1],pi[3]))
        q=sum(cat[sum(1<<j for j in range(4) if s>>pi[j]&1)] for s in multi if P&cat[s])
        orient.add((dd,q))
    data.append(f"{rain} {d} {P} {len(orient)}")
    for dd,q in sorted(orient):
        Hs=[(52,120)] if rain else no[dd]
        data.append(f"{q} {len(Hs)}")
        for tail in Hs:
            H=(0,1,2+(dd&1),5+(dd&2),1,18)+tail
            data.append(" ".join(map(str,(len(H),*H))))

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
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
bool meet(const V&x,const V&y){for(int j=0;j<(int)x.size();j++)if(x[j]&y[j])return true;return false;}
C om(int i){C c;int b=0;for(int v=0;v<4;v++)if(v!=i)c[b++]=v;return c;}
I adj(I h){for(int j=h.size()-1;j>=0;j--)for(int s=h[j]&((1<<j)-1);s;s&=s-1)h[ct(s)]|=1<<j;return h;}
int cat[16];I f5[1024];vector<C> f4[64];
void tables(){
 int b=0;for(int s=1;s<16;s++)if(bc(s)>1)cat[s]=1<<(b++);
 I p={0,1,2,3,4,5};
 do{int pos[6];for(int i=0;i<6;i++)pos[p[i]]=i;
  auto edge=[&](int i,int j){return abs(pos[i]-pos[j])==1;};
  for(int n:{4,5}){int g=0,b=0,x=0,y=0;
   for(int i=0;i<n;i++){for(int j=i+1;j<n;j++,b++)if(edge(i,j))g|=1<<b;
    if(edge(i,n))x|=1<<i;if(n==4&&edge(i,5))y|=1<<i;}
   if(n==5)f5[g].push_back(x);else f4[g].push_back({x,y,edge(4,5)});}
 }while(next_permutation(p.begin(),p.end()));
 for(auto &q:f5){sort(q.begin(),q.end());q.erase(unique(q.begin(),q.end()),q.end());}
 for(auto &q:f4){sort(q.begin(),q.end());q.erase(unique(q.begin(),q.end()),q.end());}
}
int sig(const I&a,const I&v){int s=0,b=0;for(int i=0;i<(int)v.size();i++)for(int j=i+1;j<(int)v.size();j++,b++)if(a[v[i]]>>v[j]&1)s|=1<<b;return s;}
struct Bound{M W,E,D;V allow;};
struct Choice{V z;int d,priority;};
long long probes,edgecuts,noncuts,statecuts,nodes;
struct Arena{
 I h,a,T,origin,base,idx;int n,P,nv,w,low;
 vector<C>cop;vector<I>moves;Bound init;
 int ix(C c)const{return idx[(c[0]*n+c[1])*n+c[2]];}
 Arena(I H,int pal,const Arena*par=nullptr,const Bound*old=nullptr,int mark=-1):h(H),a(adj(h)),n(h.size()),P(pal),low((1<<n)-1){
  for(int i=0;i<n;i++)origin.push_back(par&&i==n-1?mark:i);
  if(par){
   for(int e:{0,1})for(int v=par->n;v<par->nv;v++)if(has(old->allow,v)&&has(e?old->E[mark]:old->D[mark],v)){
    T.push_back(par->T[v-par->n]|(e<<(n-1)));origin.push_back(v);}
  }else{
   vector<pair<int,int>> bans;
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int l=k+1;l<n;l++)for(int m=l+1;m<n;m++){
    I v={i,j,k,l,m};int mask=(1<<i)|(1<<j)|(1<<k)|(1<<l)|(1<<m);
    for(int p:f5[sig(a,v)]){int s=0;for(int b=0;b<5;b++)if(p>>b&1)s|=1<<v[b];bans.push_back({mask,s});}}
   for(int s=1;s<=low;s++){
    if(!(s&15)||(cat[s&15]&&!(P&cat[s&15])))continue;bool ok=true;
    for(auto [m,v]:bans)if((s&m)==v){ok=false;break;}if(ok)T.push_back(s);}
  }
  nv=n+T.size();w=(nv+63)/64;init.E.assign(nv,V(w));init.D=init.E;init.allow.resize(w);
  M&E=init.E,&D=init.D;
  for(int i=0;i<nv;i++){put(init.allow,i);for(int j=0;j<nv;j++){
   if(i<n||j<n){
    int u=min(i,j),v=max(i,j);
    bool edge=v<n?bool(a[u]>>v&1):bool(T[v-n]>>u&1);
    if(i==j||edge)put(E[i],j);if(i==j||!edge)put(D[i],j);
   }else{
    if(!par||has(old->E[origin[i]],origin[j]))put(E[i],j);
    if(!par||has(old->D[origin[i]],origin[j]))put(D[i],j);
   }
  }}
  for(int l=par?n-1:3;l<n;l++)for(int i=0;i<l;i++)for(int j=i+1;j<l;j++)for(int k=j+1;k<l;k++){
   auto &F=f4[sig(a,{i,j,k,l})];if(F.empty())continue;
   array<I,16>L;array<V,16>Q;for(auto&v:Q)v.resize(w);
   for(int u=n;u<nv;u++){int v=T[u-n],p=(v>>i&1)+2*(v>>j&1)+4*(v>>k&1)+8*(v>>l&1);
    L[p].push_back(u);put(Q[p],u);}
   for(auto [x,y,e]:F)for(int u:L[x])for(int b=0;b<w;b++)(e?E:D)[u][b]&=~Q[y][b];
  }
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
 bool solve(Bound&s,const R&r,bool nr,vector<Choice>*choices=nullptr){
  auto&W=s.W;auto&E=s.E;auto&D=s.D;auto&allow=s.allow;
  int nc=cop.size();vector<pair<int,int>>req;I known(nc);
  for(auto[c,v]:r){req.push_back({ix(c),v});known[ix(c)]|=1<<v;}
  if(nr){array<I,4>L;for(auto[c,v]:r)for(int i=0;i<4;i++)if(c==om(i))L[i].push_back(v);
   for(int o=0;o<4;o++){C c=om(o);auto&z=W[ix(c)];
    for(int i:L[c[0]])for(int j:L[c[1]])if(a[i]>>j&1)for(int k:L[c[2]])if((a[i]>>k&1)&&(a[j]>>k&1))
     for(int b=0;b<w;b++)z[b]&=~(E[i][b]&E[j][b]&E[k][b]);}}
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
   for(int q=1;q<16;q++)if(P&cat[q]){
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
 // Project existence, evasion states AND both possible pair incidences.
 // A promoted vertex itself is a representative of its parent type.
 // In particular its known adjacency/nonadjacency must be included.
 void contribute(Bound&u,const Bound&s,const Arena&par)const{
  project(u.allow,s.allow);
  for(int c=0;c<(int)base.size();c++)project(u.W[c],s.W[base[c]]);
  for(int i=n-1;i<nv;i++)if(has(s.allow,i)){
   int p=origin[i];for(int b=0;b<w;b++){
    for(U m=s.E[i][b]&s.allow[b];m;m&=m-1)put(u.E[p],origin[64*b+ct(m)]);
    for(U m=s.D[i][b]&s.allow[b];m;m&=m-1)put(u.D[p],origin[64*b+ct(m)]);
   }
  }
 }
 bool concrete(){
  I z;for(auto&f:init.W)z.push_back(f[0]&low);
  // init.W may inherit parent exclusions: recompute physical safety.
  for(int c=0;c<(int)cop.size();c++){int s=0;for(int v:cop[c])s|=a[v]|(1<<v);z[c]=low&~s;}
  I totals;for(;;){I dm(z.size());int t=0;
   for(int c=0;c<(int)z.size();c++){t+=bc(z[c]);for(int q=z[c];q;q&=q-1){int v=ct(q);dm[c]|=a[v]|(1<<v);}}
   totals.push_back(t);bool ch=false;
   for(int c=0;c<(int)z.size();c++){int y=z[c];for(int d:moves[c]){if(!y)break;y&=dm[d];}ch|=y!=z[c];z[c]=y;}
   if(ch)continue;if(!z[0])return false;
   int mn=999;for(int q:z)mn=min(mn,bc(q));if(!mn)abort();
   auto paths=[&](auto&&self,int v,int ban,int depth)->long long{
    if(depth==6)return 1;long long t=0;for(int s=a[v]&~ban;s;s&=s-1){int u=ct(s);t+=self(self,u,ban|a[v]|(1<<u),depth+1);}return t;};
   long long cnt=0;for(int i=0;i<n;i++)cnt+=paths(paths,i,1<<i,1);
   if(cnt)abort();cout<<"COUNTEREXAMPLE rows";for(int q:h)cout<<" "<<q;
   cout<<" P6="<<cnt<<" three-cop round totals";for(int j:totals)cout<<" "<<j;cout<<" min fiber="<<mn<<endl;return true;
  }
 }
};
Clock::time_point stop;
enum St{CLOSED,DEPTH,TIME,CANDIDATE};
St dfs(Arena&B,Bound s,const R&r,bool nr,int depth,int level){
 if(Clock::now()>=stop)return TIME;++nodes;
 vector<Choice>Q;V best;int target=-1,bscore=99999;
 for(int sweep=0;sweep<(level==0?4:level<3?2:1);sweep++){
  if(!B.solve(s,r,nr,&Q))return CLOSED;
  if(B.concrete())return CANDIDATE;
  if(!depth||B.n>=18)return DEPTH;
  sort(Q.begin(),Q.end(),[&](auto&x,auto&y){
   return make_tuple(sz(x.z),bc(x.z[0]&B.low),x.priority,x.d,x.z)<make_tuple(sz(y.z),bc(y.z[0]&B.low),y.priority,y.d,y.z);});
  bool changed=false;int used=0;set<pair<int,V>> seen;
  for(auto &ch:Q){
   if(used>=(level==0?20:level<3?8:3)||(used&&sz(ch.z)>sz(Q[0].z)+3))break;
   V z=ch.z;cap(z,ch.d<0?s.allow:s.W[ch.d]);
   if(!seen.insert({ch.d,z}).second)continue;++used;
   Bound u={M(s.W.size(),V(B.w)),M(B.nv,V(B.w)),M(B.nv,V(B.w)),V(B.w)};
   V live(B.w);
   for(int v:el(z)){
    if(Clock::now()>=stop)return TIME;
    ++probes;R rr=r;if(ch.d>=0)rr.push_back({B.cop[ch.d],min(v,B.n)});
    if(v<B.n){
     Bound t=s;if(!B.solve(t,rr,nr))continue;put(live,v);join(u.allow,t.allow);
     for(int c=0;c<(int)t.W.size();c++)join(u.W[c],t.W[c]);
     for(int j=B.n;j<B.nv;j++)if(has(t.allow,j))for(int b=0;b<B.w;b++){
      u.E[j][b]|=t.E[j][b]&t.allow[b];u.D[j][b]|=t.D[j][b]&t.allow[b];}
    }else{
     I h=B.h;h.push_back(B.T[v-B.n]);Arena b(h,B.P,&B,&s,v);
     if(!b.solve(b.init,rr,nr))continue;put(live,v);b.contribute(u,b.init,B);
    }
   }
   if(!sz(live))return CLOSED;
   int score=10*sz(live)+bc(live[0]&B.low);
   if(score<bscore){best=live;target=ch.d;bscore=score;}
   bool delta=s.allow!=u.allow;cap(s.allow,u.allow);
   for(int c=0;c<(int)s.W.size();c++)for(int b=0;b<B.w;b++){
    U m=s.W[c][b]&~u.W[c][b];if(m){statecuts+=bc(m);delta=true;s.W[c][b]^=m;}}
   for(int i=B.n;i<B.nv;i++)if(has(s.allow,i))for(int b=0;b<B.w;b++){
    U ext=s.allow[b];if(!b)ext&=~U(B.low);
    U m=s.E[i][b]&ext&~u.E[i][b];if(m){edgecuts+=bc(m);delta=true;s.E[i][b]^=m;}
    m=s.D[i][b]&ext&~u.D[i][b];if(m){noncuts+=bc(m);delta=true;s.D[i][b]^=m;}
    // Staying is always a legal transition, regardless of type multiplicity.
    if(!has(s.E[i],i))abort();
   }
   if(delta){changed=true;if(!B.solve(s,r,nr))return CLOSED;}
  }
  if(!changed)break;
 }
 if(best.empty())abort();
 for(int v:el(best)){
  if(!has(s.allow,v)||(target>=0&&!has(s.W[target],v)))continue;
  R rr=r;if(target>=0)rr.push_back({B.cop[target],min(v,B.n)});
  St out;
  if(v<B.n)out=dfs(B,s,rr,nr,depth-1,level+1);
  else{I h=B.h;h.push_back(B.T[v-B.n]);Arena b(h,B.P,&B,&s,v);out=dfs(b,b.init,rr,nr,depth-1,level+1);}
  if(out!=CLOSED)return out;
 }
 return CLOSED;
}
struct Root{I h;R req;int w;};
int main(){
 tables();int nj;cin>>nj;auto end=Clock::now()+chrono::seconds(241);
 for(int j=0;j<nj;j++){
  int rain,d,P,count;cin>>rain>>d>>P>>count;
  using Item=pair<int,vector<Root>>;vector<Item> ori;
  for(int i=0;i<count;i++){int q,nr;cin>>q>>nr;vector<Root> roots;
   for(int x=0;x<nr;x++){int n;cin>>n;I h(n);for(int &s:h)cin>>s;R r;
    for(int v=4;v<n;v++)r.push_back({om(ct(h[v]&15)),v});
    Arena b(h,q);if(b.solve(b.init,r,!rain)){int w=0;for(auto&z:b.init.W)w+=sz(z);roots.push_back({h,r,w});}}
   sort(roots.begin(),roots.end(),[](auto&a,auto&b){return a.w<b.w;});ori.push_back({q,roots});
  }
  auto cost=[](auto&o){int w=0;for(auto&r:o.second)w+=r.w;return make_tuple(o.second.size(),w,o.first);};
  sort(ori.begin(),ori.end(),[&](auto&a,auto&b){return cost(a)<cost(b);});
  auto now=Clock::now();auto left=chrono::duration_cast<chrono::milliseconds>(end-now).count();
  stop=now+chrono::milliseconds(max(0LL,min(42000LL,(long long)left/(nj-j))));
  probes=edgecuts=noncuts=statecuts=nodes=0;int tested=0;St status=DEPTH;I last;
  for(auto &[q,roots]:ori){status=CLOSED;for(auto&r:roots){
    ++tested;last=r.h;Arena b(r.h,q);status=dfs(b,b.init,r.req,!rain,15,0);if(status!=CLOSED)break;}
   if(status!=DEPTH)break;}
  cout<<"rainbow="<<rain<<" d="<<d<<" palette="<<P<<" "<<vector<const char*>{"CLOSED","DEPTH","TIME","CANDIDATE"}[status]
      <<" root attempts="<<tested<<" nodes="<<nodes<<" probes="<<probes<<" removed directed edge/nonedge/state possibilities="
      <<edgecuts<<"/"<<noncuts<<"/"<<statecuts;
  if(status!=CLOSED){cout<<" last root";for(int s:last)cout<<" "<<s;}cout<<endl;
  if(status==CANDIDATE)break;
 }
}
'''
with TemporaryDirectory() as td:
    p=Path(td)
    (p/'exp.cpp').write_text(src)
    subprocess.run(['c++','-std=c++17','-O3',str(p/'exp.cpp'),'-o',str(p/'exp')],check=True)
    subprocess.run([str(p/'exp')],input="\n".join(data),text=True,check=True)
```
