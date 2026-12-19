```python
from itertools import combinations
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

@cache
def lr2(p,q,v):
    if any(x>y for x,y in zip(p,v)) or any(x>y for x,y in zip(q,v)): return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i],p[i],-1)]
    used=[0]*len(q); val={}; hits=0
    def visit(k):
        nonlocal hits
        if k==len(cells):
            hits+=1
            return
        i,j=cells[k]
        for x in range(val.get((i-1,j),-1)+1,val.get((i,j+1),i)+1):
            if used[x]==q[x] or (x and used[x]==used[x-1]): continue
            used[x]+=1; val[i,j]=x
            visit(k+1)
            used[x]-=1; del val[i,j]
            if hits==2:return
    visit(0)
    return hits

H=[]
for r in range(1,8):
    by={}
    for I in combinations(range(8),r):
        p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        by.setdefault(sum(p),[]).append((I,p))
    @cache
    def coeff(I):return tuple(8*sum(i<k for i in I)-r*k for k in range(1,8))
    for a,L in by.items():
        for b,Q in by.items():
            for I,p in L:
                for J,q in Q:
                    for K,t in by.get(a+b,()):
                        if lr2(p,q,t)==1:H.append(coeff(I)+coeff(J)+coeff(tuple(7-k for k in K)))
assert len(H)==8499

src=r'''
#include <algorithm>
#include <array>
#include <bitset>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using ll=long long;
constexpr int K=9,BITS=384;
using V=array<int,K>;using W=array<int,3>;using P=array<int,8>;
using B=array<P,3>;using Face=bitset<BITS>;
vector<array<int,21>> horn(8499);int rev7[128],ep[128],pos[K];
V wt;
ll dot(const V&a,const V&b){return inner_product(a.begin(),a.end(),b.begin(),0LL);}
int pop(int x){return __builtin_popcount(x);}
struct Budget{};
auto start=chrono::steady_clock::now();
double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
double deadline;
void check(){if(elapsed()>deadline)throw Budget{};}
set<W> orbit(W w){
 set<W> out;for(int z=0;z<2;z++){
  sort(w.begin(),w.end());do{out.insert(w);}while(next_permutation(w.begin(),w.end()));
  for(int &x:w)x=rev7[x];
 }return out;
}
struct Count{
 B b;P used{};int a[8][8]{},bounds[8][8]{},tail[8][9]{};
 ll n=0,cap;
 void row(int i){
  if(n>=cap)return;
  if(i==8){n++;return;}
  for(int j=i;j>=0;j--){
   int u=b[1][j]-used[j];if(j)u=min(u,used[j-1]-used[j]);
   bounds[i][j]=u;tail[i][j]=tail[i][j+1]+u;
  }
  fill(i,0,b[2][i]-b[0][i],i?b[0][i-1]:0);
 }
 void fill(int i,int j,int left,int up){
  if(j>i){
   if(left)return;
   for(int z=0;z<=i;z++)used[z]+=a[i][z];
   row(i+1);
   for(int z=0;z<=i;z++)used[z]-=a[i][z];
   return;
  }
  int hi=min(left,bounds[i][j]),lo=max(0,left-tail[i][j+1]);
  if(i)hi=min(hi,up-(b[2][i]-left));
  if(i==7)lo=max(lo,b[1][j]-used[j]);
  for(int z=lo;z<=hi && n<cap;z++){
   a[i][j]=z;fill(i,j+1,left-z,up+(i?a[i-1][j]:0));
  }
 }
};
ll lr(const B&b,ll cap){
 for(int i=0;i<8;i++)if(b[0][i]>b[2][i] || b[1][i]>b[2][i])return 0;
 Count c;c.b=b;c.cap=cap;c.row(0);return c.n;
}
B makeb(const V&g){
 B b{};for(int j=0;j<K;j++)for(int i=0;i<=pos[j]%7;i++)b[pos[j]/7][i]+=g[j];
 int total=0;for(auto p:b)total=accumulate(p.begin(),p.end(),total);
 if(total%8)abort();
 reverse(b[2].begin(),b[2].end());for(int&x:b[2])x=total/8-x;
 if(b[2][7]<0)abort();return b;
}
void printb(B b){for(P p:b){printf("(");for(int i=0;i<8;i++)printf("%s%d",i?",":"",p[i]);printf(")");}}
bool subset(const Face&a,const Face&b){return (a&b)==a;}

struct Cone{
 vector<V> ray,norm,facets;
 vector<Face> zero,facerays;
 bool build(){
  vector<pair<int,V>> hs;
  for(auto &full:horn){
   V h;int hi=-1000,lo=1000,g=0;
   for(int j=0;j<K;j++){int x=h[j]=full[pos[j]];hi=max(hi,x);lo=min(lo,x);}
   if(hi<=0)return false;
   if(lo>=0)continue;
   for(int x:h)g=gcd(g,x);
   int n=0;for(int &x:h){x/=g;n+=abs(x);}
   hs.push_back({n,h});
  }
  sort(hs.begin(),hs.end());hs.erase(unique(hs.begin(),hs.end()),hs.end());
  for(int i=0;i<K;i++){
   V v{};v[i]=1;ray.push_back(v);norm.push_back(v);
   Face t;for(int j=0;j<K;j++)if(i!=j)t.set(j);zero.push_back(t);
  }
  for(const auto &[sz,h]:hs){
   ll sl[BITS];int n=ray.size();ll lo=1LL<<60,hi=-lo;
   for(int i=0;i<n;i++){sl[i]=dot(h,ray[i]);lo=min(lo,sl[i]);hi=max(hi,sl[i]);}
   if(hi<=0)return false;
   if(lo>=0)continue;
   check();int f=norm.size();if(f>=BITS)throw Budget{};
   vector<V> nr;vector<Face> nz;
   for(int i=0;i<n;i++)if(sl[i]>=0){
    nr.push_back(ray[i]);Face u=zero[i];if(!sl[i])u.set(f);nz.push_back(u);
   }
   for(int i=0;i<n;i++)if(sl[i]>0)for(int j=0;j<n;j++)if(sl[j]<0){
    Face u=zero[i]&zero[j];if(u.count()<K-2)continue;
    bool adj=true;for(int t=0;t<n;t++)if(t!=i && t!=j && subset(u,zero[t])){adj=false;break;}
    if(!adj)continue;
    ll g=0,z[K];for(int t=0;t<K;t++){z[t]=sl[i]*ray[j][t]-sl[j]*ray[i][t];g=gcd(g,z[t]);}
    V v;for(int t=0;t<K;t++){if(z[t]/g>1000000)throw Budget{};v[t]=z[t]/g;}
    nr.push_back(v);u.set(f);nz.push_back(u);
   }
   if(nr.size()>BITS)throw Budget{};
   ray.swap(nr);zero.swap(nz);norm.push_back(h);
  }
  vector<Face> all(norm.size());
  for(int i=0;i<(int)ray.size();i++)for(int j=0;j<(int)norm.size();j++)if(zero[i][j])all[j].set(i);
  for(int j=0;j<(int)all.size();j++){
   bool maximal=true;
   for(int t=0;t<(int)all.size();t++)if(j!=t && subset(all[j],all[t]) && (all[j]!=all[t] || t<j)){maximal=false;break;}
   if(maximal){facets.push_back(norm[j]);facerays.push_back(all[j]);}
  }
  return true;
 }
};

struct Cover{
 Cone &c;V generic{};int index=8,selected[K]{};
 ll cells=0,volume=0,npoints=0;
 struct Point{V v;vector<ll>s;};
 vector<Point> minimal;
 Cover(Cone &cc):c(cc){
  int g=8;for(int t:wt)g=gcd(g,t);index=8/g;
  for(V&r:c.ray){
   int m=8/gcd(8LL,dot(wt,r));for(int j=0;j<K;j++){r[j]*=m;generic[j]+=r[j];}
  }
 }
 void point(V v){
  npoints++;vector<ll>s;for(auto &h:c.facets){ll a=dot(v,h);if(a<=0)abort();s.push_back(a);}
  if(dot(wt,v)%8 || *min_element(v.begin(),v.end())<=0)abort();
  auto le=[](const vector<ll>&a,const vector<ll>&b){
   for(int i=0;i<(int)a.size();i++)if(a[i]>b[i])return false;return true;
  };
  for(auto &p:minimal)if(le(p.s,s))return;
  minimal.erase(remove_if(minimal.begin(),minimal.end(),[&](const Point&p){return le(s,p.s);}),minimal.end());
  minimal.push_back({v,s});
 }
 void simplex(){
  if((cells++&63)==0)check();
  ll m[K][2*K]{},prev=1;
  for(int i=0;i<K;i++)for(int j=0;j<K;j++){m[i][j]=c.ray[selected[j]][i];m[i][K+j]=(i==j);}
  for(int j=0;j<K;j++){
   int p=j;while(p<K && !m[p][j])p++;if(p==K)abort();
   if(p!=j)for(int t=j;t<2*K;t++)swap(m[j][t],m[p][t]);
   ll a=m[j][j];
   for(int i=0;i<K;i++)if(i!=j){
    ll b=m[i][j];for(int t=j+1;t<2*K;t++){
     ll u=a*m[i][t]-b*m[j][t];
     if(u%prev)abort();u/=prev;
     if(abs(u)>100000000)throw Budget{};m[i][t]=u;
    }
    m[i][j]=0;
   }prev=a;
  }
  ll d=abs(prev);if(d%index)abort();volume+=d/index;
  if(volume>500000 || d>65536)throw Budget{};
  if(prev<0)for(auto &row:m)for(int j=K;j<2*K;j++)row[j]=-row[j];
  bool open[K];for(int i=0;i<K;i++){
   ll s=0;for(int j=0;j<K;j++)s+=m[i][K+j]*generic[j];
   if(!s)for(int j=0;j<K && !s;j++)s=m[i][K+j];
   if(!s)abort();open[i]=(s>0);
  }
  auto emit=[&](V u){
   V v{};for(int i=0;i<K;i++){
    ll s=0;for(int j=0;j<K;j++)s+=c.ray[selected[j]][i]*ll(u[j]?u[j]:(open[j]?d:0));
    if(s%d || s/d>100000000)abort();v[i]=s/d;
   }
   if(dot(v,wt)%8)return false;point(v);return true;
  };
  if(d==index){if(!emit(V{}))abort();return;}
  // X^{-1} Z^K / Z^K, represented by numerator vectors modulo |det X|.
  // Retain exactly the classes satisfying the degree-eight trace congruence.
  set<V> seen;vector<V> q(1);seen.insert(V{});
  for(size_t i=0;i<q.size();i++)for(int j=0;j<K;j++){
   V z;for(int a=0;a<K;a++){ll v=(q[i][a]+m[a][K+j])%d;z[a]=v<0?v+d:v;}
   if(seen.insert(z).second)q.push_back(z);
  }
  if(q.size()!=d)abort();ll kept=0;
  for(auto z:q)kept+=emit(z);if(kept!=d/index)abort();
 }
 void pull(Face face,int dim){
  if(face.count()==dim){
   int j=K-dim;for(int i=0;i<(int)c.ray.size();i++)if(face[i])selected[j++]=i;
   simplex();return;
  }
  vector<Face> subs;
  for(const Face&f:c.facerays){
   Face v=face&f;if(v==face || v.none())continue;
   bool skip=false;for(auto &s:subs)if(subset(v,s)){skip=true;break;}
   if(skip)continue;
   subs.erase(remove_if(subs.begin(),subs.end(),[&](const Face&s){return subset(s,v);}),subs.end());subs.push_back(v);
  }
  int apex=-1,best=-1;
  for(int i=0;i<(int)c.ray.size();i++)if(face[i]){
   int s=0;for(auto &v:subs)s+=v[i];
   if(s>best){apex=i;best=s;}
  }
  if(apex<0 || best==(int)subs.size())abort();
  selected[K-dim]=apex;for(auto &v:subs)if(!v[apex])pull(v,dim-1);
 }
 void run(){Face all;for(int i=0;i<(int)c.ray.size();i++)all.set(i);pull(all,K);if(npoints!=volume)abort();}
};

int main(){
 setvbuf(stdout,nullptr,_IOLBF,0);
 for(auto &h:horn)for(int &x:h)if(scanf("%d",&x)!=1)abort();
 for(int w=0;w<128;w++){
  int a=0;for(int j=0;j<=7;j++){
   if(j==7 || (w>>j&1)){int k=j+1-a;ep[w]+=k*(k-1)/2;a=j+1;}
   if(j<7)rev7[w]|=((w>>j)&1)<<(6-j);
  }
 }
 vector<W> todo;
 for(int a=0;a<128;a++)for(int b=a;b<128;b++)for(int c=b;c<128;c++){
  W w={a,b,c};
  if(pop(a)+pop(b)+pop(c)==K && 21-ep[a]-ep[b]-ep[c]>=3 && *orbit(w).begin()==w)todo.push_back(w);
 }
 printf("nine-gap orbits to test: %zu\n",todo.size());
 ll cnt[3]{},ordered[3]{},ncells=0,vol=0,ng=0;int done=0;map<int,int> antichain;
 for(W w:todo){
  if(elapsed()>218)break;
  int k=0;
  for(int j=0;j<21;j++)if(w[j/7]>>(j%7)&1){pos[k]=j;wt[k++]=1+j%7;}
  if(k!=K)abort();
  int outcome=0;deadline=min(225.,elapsed()+4.);
  try{
   Cone c;if(c.build()){
    Cover v(c);v.run();outcome=1;
    sort(v.minimal.begin(),v.minimal.end(),[](auto &a,auto &b){
     B x=makeb(a.v),y=makeb(b.v);
     return make_pair(accumulate(x[2].begin(),x[2].end(),0),x)<make_pair(accumulate(y[2].begin(),y[2].end(),0),y);
    });
    for(auto &p:v.minimal){
     auto b=makeb(p.v);ll n=lr(b,4);
     if(n<4){
      printf("SURVIVOR gap masks %d,%d,%d base %lld ",w[0],w[1],w[2],n);printb(b);puts("");
      for(int M=2;M<=8;M++){
       B z=b;for(auto &q:z)for(int &x:q)x*=M;
       ll y=lr(z,1LL<<60);printf("F(%d)=%lld\n",M,y);
       if(n==3 && y!=2*M+1 && y!=(M+2)*(M+1)/2)return 0;
      }return 0;
     }
    }
    if(!cnt[1]){
     auto b=makeb(v.minimal.front().v);
     printf("first covered support %d,%d,%d; rays=%zu facets=%zu simplices=%lld volume=%lld minimal=%zu; first g ",
            w[0],w[1],w[2],c.ray.size(),c.facets.size(),v.cells,v.volume,v.minimal.size());printb(b);
     printf(" exact F(1)=%lld\n",lr(b,1LL<<60));
    }
    ncells+=v.cells;vol+=v.volume;ng+=v.minimal.size();antichain[v.minimal.size()]++;
   }
  }catch(const Budget&){outcome=2;}
  cnt[outcome]++;ordered[outcome]+=orbit(w).size();done++;
  if(done%2000==0)printf("progress %d; covered %lld; budgets %lld; seconds %.1f\n",done,cnt[1],cnt[2],elapsed());
 }
 printf("processed %d/%zu; orbit outcomes infeasible=%lld covered=%lld budget=%lld; ordered outcomes %lld %lld %lld\n",
        done,todo.size(),cnt[0],cnt[1],cnt[2],ordered[0],ordered[1],ordered[2]);
 printf("completed covers: simplices=%lld half-open lattice representatives with multiplicity=%lld minimal witnesses=%lld; antichain sizes",ncells,vol,ng);
 for(auto [k,v]:antichain)printf(" %d:%d",k,v);printf("; seconds %.1f\n",elapsed());
}
'''
with TemporaryDirectory() as td:
    p=Path(td)/"nine.cc";p.write_text(src);exe=str(Path(td)/"nine")
    subprocess.run(["c++","-O3","-std=c++17",str(p),"-o",exe],check=True)
    subprocess.run([exe],input="\n".join(" ".join(map(str,h)) for h in H),text=True,check=True)
```
