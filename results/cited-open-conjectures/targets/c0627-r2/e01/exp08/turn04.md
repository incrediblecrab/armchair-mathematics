```python
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
int pc(int x){return __builtin_popcount((unsigned)x);}
int ix(int x){return __builtin_ctz((unsigned)x);}
template<class C> int total(const C &c){return accumulate(c.begin(),c.end(),0);}
template<class C> void show(const C &c){for(int x:c)printf(" %d",x);}

template<int N> struct Test {
 static constexpr int M=N*(N-1)/2, K=1<<N, P=(N==5?243:2187);
 using Cap=array<int,M>;
 int q,d[N]{},b[P],S[P],T[P],R[P],nc[K]{},cc[K][N],bd[K][N];
 int hot[P],nh,t,z,odd,sub[K],hi[N],suffix[N+1],order[N][N+1];
 array<int,N> h{};
 Test(const Cap &c,int Q):q(Q){
  int adj[N]{},od[N]{},a[N][N]{},e=0;
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
   int x=c[e++];a[i][j]=a[j][i]=x;d[i]+=x;d[j]+=x;
   if(x){adj[i]|=1<<j;adj[j]|=1<<i;}
   if(x&1){od[i]|=1<<j;od[j]|=1<<i;}
  }
  int k=0;
  for(int s=0;s<K;s++){
   int rem=K-1-s, ds[N]{},bt[K];bt[0]=0;
   for(int u=0;u<N;u++)for(int m=rem;m;m&=m-1)ds[u]+=a[u][ix(m)];
   // Increasing order ensures the smaller submask has already been filled.
   for(int m=0;;m=(m-rem)&rem){
    if(m)bt[m]=bt[m&(m-1)]+ds[ix(m)];
    S[k]=s;T[k]=m;R[k]=rem^m;b[k++]=bt[m];
    if(m==rem)break;
   }
   for(int left=s;left;){
    int comp=0,front=left&-left,bound=0;
    while(front){int v=ix(front);comp|=1<<v;bound^=od[v];
     front=(front|(adj[v]&left))&~comp;}
    cc[s][nc[s]]=comp;bd[s][nc[s]++]=bound;left^=comp;
   }
  }
  assert(k==P);
 }
 bool violates(int i){
  int r=R[i],sl=b[i]-q*(sub[T[i]]-sub[S[i]])+z*((T[i]&1)-(S[i]&1));
  if(sl<0)return true;
  if(nc[r]<=1||sl>=nc[r])return false;
  int tau=0;for(int j=0;j<nc[r];j++)
   tau+=(pc(cc[r][j]&odd)+pc(bd[r][j]&T[i]))&1;
  return sl<tau;
 }
 bool rec(int v,int left){
  if(v<N){
   int low=max(int(z&&v==0),left-suffix[v+1]),up=min(hi[v],left);
   for(int j=0;j<=hi[v];j++){
    int x=order[v][j];if(x<low||x>up)continue;
    h[v]=x;if(rec(v+1,left-x))return true;
   }
   return false;
  }
  if(left)return false;
  odd=z;for(int i=0;i<N;i++)odd^=(h[i]&1)<<i;
  sub[0]=0;for(int m=1;m<K;m++)sub[m]=sub[m&(m-1)]+h[ix(m)];
  for(int j=0;j<nh;j++)if(violates(hot[j]))return false;
  for(int i=0;i<P;i++)if(violates(i)){hot[nh++]=i;return false;}
  return true;
 }
 bool find(int target,int bridge){
  t=target;z=bridge;nh=0;assert((q*t-z)%2==0);
  int ds=accumulate(d,d+N,0)+z;suffix[N]=0;
  for(int v=N-1;v>=0;v--){
   int dv=d[v]+(v==0?z:0);hi[v]=dv/q;suffix[v]=suffix[v+1]+hi[v];
   for(int j=0;j<=hi[v];j++)order[v][j]=j;
   stable_sort(order[v],order[v]+hi[v]+1,[&](int a,int b){
    return abs(a*ds-t*dv)<abs(b*ds-t*dv);});
  }
  return t<=suffix[0]&&rec(0,t);
 }
};
template<int N> auto extract(typename Test<N>::Cap c,int q,int t,int z){
 assert(Test<N>(c,q).find(t,z));
 for(int i=0;i<(int)c.size();i++){
  int l=0,r=c[i];while(l<r){int m=(l+r)/2;c[i]=m;
   if(Test<N>(c,q).find(t,z))r=m;else l=m+1;}c[i]=l;
 }
 assert(2*total(c)==q*t-z);
 int d[N]{};d[0]=z;int e=0;
 for(int u=0;u<N;u++)for(int v=u+1;v<N;v++){d[u]+=c[e];d[v]+=c[e++];}
 for(int a:d)assert(a%q==0);return c;
}

using A=Test<5>::Cap;using B=Test<7>::Cap;
mt19937 rng(27182818);
int draw(int l,int r){return uniform_int_distribution<int>(l,r)(rng);}
template<class C> C allocate(int len,int q,int mode){
 C c{};int n=c.size();vector<int> p(n);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),rng);
 if(mode==0){
  for(int i:p){c[i]=min(q-1,len);len-=c[i];}
 }else if(mode==1){
  for(int j=0;j<n;j++){int x=draw(max(0,len-(n-1-j)*(q-1)),min(len,q-1));
   c[p[j]]=x;len-=x;}
 }else{
  int step=mode==2?1:max(2,q/4);
  while(len){int i=draw(0,n-1),x=min({step,len,q-1-c[i]});c[i]+=x;len-=x;}
 }
 assert(!len);return c;
}
void paired(int q){
 auto stop=Clock::now()+chrono::seconds(32);
 int both[4]{},lo[2]={100,100},hi[2]{},best=1000,done=0,exmask[2]{};
 A ea;B eb;
 for(int j=0;j<2400 && Clock::now()<stop;j++){
  int length=22*q-12,ls=draw(length-21*(q-1),10*(q-1));
  A a=allocate<A>(ls,q,j%4);B b=allocate<B>(length-ls,q,(j/4)%4);
  assert(total(a)+total(b)+1==22*q-11);
  Test<5> L(a,q);Test<7> R(b,q);int mask[2]{};
  for(int t=0;t<=15;t++){int z=t&1;
   if(L.find(t,z)&&R.find(22-t,z))mask[z]|=1<<t;}
  for(int z=0;z<2;z++){
   int s=pc(mask[z]);lo[z]=min(lo[z],s);hi[z]=max(hi[z],s);}
  int flags=(mask[0]!=0)+2*(mask[1]!=0);both[flags]++;done++;
  int score=10*pc(mask[0])+pc(mask[1]);
  if(score<best){best=score;ea=a;eb=b;copy(mask,mask+2,exmask);}
  if(!flags)break;
 }
 printf("q=%d tested=%d outcomes [neither,z0_only,z1_only,both]:",q,done);show(both);
 printf(" matching_left_total_count_ranges z0=[%d,%d] z1=[%d,%d]\n",lo[0],hi[0],lo[1],hi[1]);
 printf("fewest-matches example: A");show(ea);printf(" B");show(eb);puts("");
 for(int z=0;z<2;z++){
  printf("z=%d exact compatible left totals:",z);
  for(int t=0;t<=15;t++)if((exmask[z]>>t)&1)printf(" %d",t);
  if(exmask[z]){
   int t=ix(exmask[z]);printf("; first-total factor A");show(extract<5>(ea,q,t,z));
   printf(" B");show(extract<7>(eb,q,22-t,z));
  }puts("");
 }fflush(stdout);
}

// Exact maximum K5 length failing a specified local total. A ternary box
// is reduced up to all vertex permutations for z=0, root-fixing ones for z=1.
struct Box{A lo,hi;int su;};
vector<Box> boxes(int root){
 vector<array<int,10>> actions;int id[5][5],k=0,pw[11];pw[0]=1;
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)id[i][j]=id[j][i]=k++;
 for(int i=0;i<10;i++)pw[i+1]=3*pw[i];
 array<int,5> p={0,1,2,3,4};
 do{if(root&&p[0])continue;array<int,10> g{};k=0;
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)g[k++]=id[p[i]][p[j]];
  actions.push_back(g);
 }while(next_permutation(p.begin(),p.end()));
 vector<char> seen(pw[10]);vector<Box> out;
 for(int code=pw[10]-1;code>=0;code--){if(seen[code])continue;
  A v;int a=code;Box b{};
  for(int i=0;i<10;i++){v[i]=a%3;a/=3;b.lo[i]=3*v[i];b.hi[i]=3*v[i]+2;}
  b.su=total(b.hi);out.push_back(b);
  for(auto &g:actions){int c=0;for(int i=0;i<10;i++)c+=pw[g[i]]*v[i];seen[c]=1;}
 }
 stable_sort(out.begin(),out.end(),[](auto &a,auto &b){return a.su>b.su;});return out;
}
int worst,target;A bad;long long nodes;Clock::time_point cutoff;
bool bound(A lo,A hi,int su){
 if(su<=worst)return true;
 if((++nodes&255)==0&&Clock::now()>=cutoff)return false;
 int gap=su-worst-1,choice=-1,score=-1;
 for(int i=0;i<10;i++){
  lo[i]=max(lo[i],hi[i]-gap);int w=hi[i]-lo[i];
  if(w && 16*w+lo[i]>score){choice=i;score=16*w+lo[i];}
 }
 if(Test<5>(lo,9).find(target,target&1))return true;
 if(total(lo)>worst){worst=total(lo);bad=lo;}
 if(choice<0)return true;
 if(!Test<5>(hi,9).find(target,target&1)){worst=su;bad=hi;return true;}
 int e=choice,l=lo[e],h=hi[e],mid=(l+h)/2;
 lo[e]=mid+1;if(!bound(lo,hi,su))return false;
 lo[e]=l;hi[e]=mid;return bound(lo,hi,su-h+mid);
}
int main(){
 for(int q:{9,27,81})paired(q);
 auto b0=boxes(0),b1=boxes(1);
 for(int t:{2,4,6,8,10,12,14,1,3,5,7,9,11,13,15}){
  target=t;worst=0;bad={};nodes=0;int upper=0;
  cutoff=Clock::now()+chrono::seconds(10);
  for(auto &b:((t&1)?b1:b0)){
   if(b.su<=worst)break;
   if(!bound(b.lo,b.hi,b.su)){upper=b.su;break;}
  }
  assert(total(bad)==worst&&!Test<5>(bad,9).find(t,t&1));
  printf("K5 q=9 z=%d t=%d max_failing_length=[%d,%d] bad_cap",t&1,t,worst,max(worst,upper));
  show(bad);printf(" nodes=%lld\n",nodes);fflush(stdout);
 }
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "search.cpp").write_text(src)
    subprocess.run([compiler, "-O3", "-std=c++17", str(p / "search.cpp"), "-o", str(p / "search")], check=True)
    subprocess.run([str(p / "search")], check=True, timeout=260)
```
