```python
from itertools import permutations, combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# The no-clique list is the conditional frontier from turn 8. Restore the
# reflected 8-vertex root because the palette is fixed in labeled coordinates.
no = {
    0: [(52,56),(20,120),(20,24,40),(20,120,40),(52,56,56),(20,24,104),
        (52,56,104),(20,120,120),(52,56,184),(20,120,248)],
    3: [(52,56),(20,120),(52,56,56),(52,88,56),(20,24,104),(52,56,104),
        (52,88,104),(20,120,104),(20,24,120),(20,120,120),(52,56,184),(20,120,248)]
}
seeds = [(1,d,(52,120)) for d in range(4)]
seeds += [(0,d,s) for d,ls in no.items() for s in ls]
multi = [s for s in range(1,16) if s.bit_count()>1]
cat = {s:1<<i for i,s in enumerate(multi)}

def orientations(d,p):
    def edge(i,j):
        return (i-j)%2 or (d & (1 if i%2==0 else 2))
    ans=set()
    for a in permutations(range(4)):
        if not all(edge(a[i],a[(i+1)%4]) for i in range(4)): continue
        dd=int(bool(edge(a[0],a[2])))+2*int(bool(edge(a[1],a[3])))
        q=sum(cat[sum(1<<j for j in range(4) if s>>a[j]&1)] for s in multi if p&cat[s])
        ans.add((dd,q))
    return sorted(ans)

data=[str(len(seeds))]
for rain,d,s in seeds:
    h=(0,1,2+(d&1),5+(d&2),1,18)+s
    data.append(" ".join(map(str,(rain,d,len(h),*h))))
jobs=[]
for k in range(7,12):
    for rain in (0,1):
        for d in (0,1,3):
            for q in combinations(multi,k):
                p=sum(cat[s] for s in q)
                ori=orientations(d,p)
                if ori[0]==(d,p):
                    jobs.append((rain,d,p,ori))
data.append(str(len(jobs)))
for rain,d,p,ori in jobs:
    data.append(" ".join(map(str,(rain,d,p,len(ori),*(x for z in ori for x in z)))))

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <memory>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using U=uint64_t; using V=vector<U>; using I=vector<int>; using Mat=vector<V>;
using C=array<int,3>; using R=vector<pair<C,int>>; using Clock=chrono::steady_clock;
int wt(int x){return __builtin_popcount((unsigned)x);}
int ct(U x){return __builtin_ctzll(x);}
int sz(const V&z){int c=0;for(U u:z)c+=__builtin_popcountll(u);return c;}
void put(V&z,int v){z[v>>6]|=U(1)<<(v&63);}
void del(V&z,int v){z[v>>6]&=~(U(1)<<(v&63));}
bool has(const V&z,int v){return (z[v>>6]>>(v&63))&1;}
I elements(const V&z){I out;for(int b=0;b<(int)z.size();b++)for(U s=z[b];s;s&=s-1)out.push_back(64*b+ct(s));return out;}
bool meet(const V&a,const V&b){for(int i=0;i<(int)a.size();i++)if(a[i]&b[i])return true;return false;}
C om(int i){C c;int j=0;for(int v=0;v<4;v++)if(v!=i)c[j++]=v;return c;}
I adj(const I&h){I a=h;for(int j=0;j<(int)h.size();j++)for(int s=h[j];s;s&=s-1)a[ct(s)]|=1<<j;return a;}
int cat[16];I f5[1024];vector<array<int,3>> f4[64];
void tables(){
 int j=0;for(int s=1;s<16;s++)if(wt(s)>1)cat[s]=1<<(j++);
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
long long pc(const I&a,int v,int ban,int depth){if(depth==6)return 1;long long t=0;for(int s=a[v]&~ban;s;s&=s-1){
 int w=ct(s);t+=pc(a,w,ban|a[v]|(1<<w),depth+1);}return t;}
long long work[10]={};
struct A{
 I h,a,T;int n,t,nv,w,low;
 Mat N,non,safe;vector<C> cop;vector<I> M;I idx;
 int ix(C c)const{return idx[(c[0]*n+c[1])*n+c[2]];}
 A(I H,int P,const A* par=nullptr,int mark=-1):h(H),a(adj(h)),n(h.size()),low((1<<n)-1){
  I origin;
  if(par){
   for(int b:{0,1})for(int j=0;j<par->t;j++){
    int u=par->n+j,s=par->T[j];if(cat[s&15]&&!(P&cat[s&15]))continue;
    if(has(b?par->N[mark]:par->non[mark],u)){T.push_back(s|(b<<(n-1)));origin.push_back(u);}
   }
  }else{
   vector<pair<int,int>> bans;
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int l=k+1;l<n;l++)for(int m=l+1;m<n;m++){
    I v={i,j,k,l,m};int mask=(1<<i)|(1<<j)|(1<<k)|(1<<l)|(1<<m);
    for(int p:f5[sig(a,v)]){int s=0;for(int b=0;b<5;b++)if(p>>b&1)s|=1<<v[b];bans.push_back({mask,s});}
   }
   for(int s=1;s<=low;s++){
    if(!(s&15)||(cat[s&15]&&!(P&cat[s&15])))continue;bool good=true;
    for(auto [m,v]:bans)if((s&m)==v){good=false;break;}if(good)T.push_back(s);
   }
  }
  t=T.size();nv=n+t;w=(nv+63)/64;N.assign(nv,V(w));non.assign(nv,V(w));
  for(int i=0;i<n;i++){put(N[i],i);for(int s=a[i];s;s&=s-1)put(N[i],ct(s));}
  for(int i=0;i<t;i++){int v=n+i;for(int s=T[i];s;s&=s-1){int u=ct(s);put(N[v],u);put(N[u],v);}
   for(int j=0;j<t;j++){
    if(!par||has(par->N[origin[i]],origin[j]))put(N[v],n+j);
    if(!par||has(par->non[origin[i]],origin[j]))put(non[v],n+j);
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
 }

 // Each member of needs is a set of types at least one of which must
 // actually exist. A type incompatible with every member of one such
 // set cannot occur anywhere, even in a different branch of play.
 bool solve(int P,const R&r,bool nr,Mat&W,vector<V>*needs,bool arcs){
  V allow(w);for(int i=0;i<n;i++)put(allow,i);
  for(int j=0;j<t;j++)if(!cat[T[j]&15]||(P&cat[T[j]&15]))put(allow,n+j);
  W=safe;int nc=W.size();vector<pair<int,int>> req;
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
     for(int b=0;b<w;b++)for(U s=W[c][b];s;s&=s-1){
      alive=true;auto &z=N[64*b+ct(s)];for(int j=0;j<w;j++)f[j]|=z[j];}
     if(!alive)return false;
    }
    bool ch=false;
    for(int c=0;c<nc;c++)for(int b=0;b<w;b++){U y=W[c][b];
     for(int d:M[c]){if(!y)break;y&=u[d][b];}ch|=y!=W[c][b];W[c][b]=y;}
    if(!ch)break;
   }
   if(!arcs)return true;
   set<V> sets;
   for(int s=1;s<16;s++)if(P&cat[s]){
    bool got=false;for(int v=4;v<n;v++)if((h[v]&15)==s)got=true;if(got)continue;
    V z(w);for(int j=0;j<t;j++)if((T[j]&15)==s&&has(allow,n+j))put(z,n+j);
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
    if(!ok){del(allow,v);removed=true;++work[4];break;}
   }
   if(!removed){if(needs)*needs=move(ac);return true;}
  }
 }

 vector<I> actual(){
  I z;for(auto&f:safe)z.push_back(int(f[0]&low));vector<I> hist;
  for(;;){
   hist.push_back(z);I dom(z.size());
   for(int c=0;c<(int)z.size();c++)for(int s=z[c];s;s&=s-1){int v=ct(s);dom[c]|=a[v]|(1<<v);}
   bool ch=false;for(int c=0;c<(int)z.size();c++){
    int y=z[c];for(int d:M[c]){if(!y)break;y&=dom[d];}ch|=z[c]!=y;z[c]=y;}
   if(!ch)return hist;
  }
 }
};
int nodes;Clock::time_point deadline,stop;
enum Status{CLOSED,DEPTH,CAP,CANDIDATE};
Status search(A&B,int P,const R&r,bool nr,int dep){
 if(nodes>=2000||Clock::now()>=stop)return CAP;
 ++nodes;++work[0];Mat W;vector<V> needs;
 if(!B.solve(P,r,nr,W,&needs,true)){++work[1];return CLOSED;}
 auto hist=B.actual();
 if(hist.back()[0]){
  long long p6=0;for(int v=0;v<B.n;v++)p6+=pc(B.a,v,1<<v,1);
  int mn=999;for(int s:hist.back())mn=min(mn,wt(s));if(p6||!mn)abort();
  printf("CANDIDATE rows");for(int s:B.h)printf(" %d",s);printf("; oriented P6=%lld; three-cop round totals",p6);
  for(auto&z:hist){int sum=0;for(int s:z)sum+=wt(s);printf(" %d",sum);}printf("; minimum fiber=%d\n",mn);fflush(stdout);return CANDIDATE;
 }
 if(dep==0||B.n>=16)return DEPTH;
 int best=1<<28,target=-1,kind=-1;V opts;
 // An existence obligation can be promoted without asserting that its
 // representative wins any particular state. Prefer the stronger reply
 // obligation on a tie, since it additionally specifies a winning state.
 if(!needs.empty()){best=sz(needs.front());opts=needs.front();kind=0;}
 I known(B.cop.size());
 for(auto [c,v]:r)known[B.ix(c)]|=1<<v;
 auto offer=[&](V z,int d,int k){
  int size=sz(z);if(!size)abort();
  if(size<best||(size==best&&k>kind)){best=size;target=d;kind=k;opts=move(z);}
 };
 for(auto [c,v]:r){
  int ci=B.ix(c),rank=0;
  while(hist[rank][ci]>>v&1)++rank;
  if(!rank)abort();
  for(int d:B.M[ci]){
   if(known[d]&B.N[v][0])continue;
   V z=W[d];for(int b=0;b<B.w;b++)z[b]&=B.N[v][b];
   bool descend=!(hist[rank-1][d]&(B.a[v]|(1<<v)));offer(move(z),d,descend?3:2);
  }
 }
 for(int d=0;d<(int)W.size();d++)if(!known[d])offer(W[d],d,1);
 if(kind<0)abort();++work[5+kind];
 for(int v:elements(opts)){
  if(nodes>=2000||Clock::now()>=stop)return CAP;
  R rr=r;if(target>=0)rr.push_back({B.cop[target],min(v,B.n)});
  Status s;
  if(v<B.n)s=search(B,P,rr,nr,dep-1);
  else{I h=B.h;h.push_back(B.T[v-B.n]);A child(h,P,&B,v);s=search(child,P,rr,nr,dep-1);}
  if(s!=CLOSED)return s;
 }
 return CLOSED;
}
struct Root{int rain,d;I h;R req;unique_ptr<A> b;};
struct Job{int rain,d,p;vector<pair<int,int>> ori;};
int main(){
 tables();int m;scanf("%d",&m);vector<Root> roots(m);
 for(auto&r:roots){int n;scanf("%d%d%d",&r.rain,&r.d,&n);r.h.resize(n);
  for(int&v:r.h)scanf("%d",&v);for(int i=4;i<n;i++)r.req.push_back({om(ct(r.h[i]&15)),i});
  r.b=make_unique<A>(r.h,2047);
 }
 int nj;scanf("%d",&nj);vector<Job> jobs(nj);
 for(auto&j:jobs){int n;scanf("%d%d%d%d",&j.rain,&j.d,&j.p,&n);for(int i=0;i<n;i++){int d,p;scanf("%d%d",&d,&p);j.ori.push_back({d,p});}}
 deadline=Clock::now()+chrono::seconds(239);
 map<tuple<int,int,int>,array<int,6>> report;
 vector<array<int,5>> frontier;
 for(int k=7;k<=11;k++){
  vector<Job*> batch;for(auto&j:jobs)if(wt(j.p)==k)batch.push_back(&j);
  auto levelstart=Clock::now();
  auto levelend=min(deadline,levelstart+chrono::seconds(k==7?66:k==8?70:k==9?56:k==10?33:14));
  for(int jj=0;jj<(int)batch.size();jj++){
   auto&j=*batch[jj];auto&cnt=report[{k,j.rain,j.d}];
   if(Clock::now()>=levelend){cnt[5]++;frontier.push_back({k,j.rain,j.d,j.p,5});continue;}
   vector<pair<int,I>> choices;bool rootloss=false;
   for(auto [dd,q]:j.ori){
    I alive;
    for(int i=0;i<m;i++)if(roots[i].rain==j.rain&&roots[i].d==dd){
     Mat W;if(roots[i].b->solve(q,roots[i].req,!j.rain,W,nullptr,true))alive.push_back(i);
    }
    if(alive.empty()){rootloss=true;break;}
    choices.push_back({q,move(alive)});
   }
   if(rootloss){cnt[0]++;continue;}
   stable_sort(choices.begin(),choices.end(),[](auto&a,auto&b){return a.second.size()<b.second.size();});
   stop=min(levelend,Clock::now()+chrono::milliseconds(k==11?3500:k==10?1200:700));
   Status result=DEPTH;nodes=0;
   for(auto &[q,alive]:choices){
    result=CLOSED;
    for(int i:alive){
     auto &r=roots[i];A b(r.h,q);result=search(b,q,r.req,!j.rain,7);
     if(result!=CLOSED)break;
    }
    if(result==CLOSED||result==CANDIDATE||result==CAP)break;
   }
   if(result==CANDIDATE)return 0;
   cnt[1+result]++;if(result!=CLOSED)frontier.push_back({k,j.rain,j.d,j.p,1+result});
  }
  for(auto &[key,c]:report)if(get<0>(key)==k){
   auto [kk,r,d]=key;printf("kextra=%d rainbow=%d diagonals=%d root-loss=%d tree-closed=%d depth=%d budget=%d untested=%d\n",
     kk,r,d,c[0],c[1],c[2],c[3],c[5]);}
  fflush(stdout);
 }
 printf("work nodes=%lld relaxed losses=%lld incompatible types removed=%lld splits existence=%lld initial-placement=%lld reply=%lld rank-decreasing reply=%lld\n",
  work[0],work[1],work[4],work[5],work[6],work[7],work[8]);
 printf("unresolved (extra count,rainbow,diagonals,11-bit palette,status) ordered mask bits 3,5,6,7,9,10,11,12,13,14,15\n");
 for(auto z:frontier)printf("(%d,%d,%d,%d,%d) ",z[0],z[1],z[2],z[3],z[4]);puts("");
}
'''
with TemporaryDirectory() as td:
    p=Path(td)
    (p/'exp.cpp').write_text(src)
    subprocess.run(['c++','-std=c++17','-O3',str(p/'exp.cpp'),'-o',str(p/'exp')],check=True)
    subprocess.run([str(p/'exp')],input="\n".join(data),text=True,check=True)
```
