```python
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import hashlib, shutil, subprocess

# The previous sandbox's tree files are unavailable, but their published
# digests commit to every byte. Independently reconstruct the legal
# children and leaf contradictions, emitting the implied preorder bytes.
# Accept only if the entire resulting stream matches the previous proof.
work = Path(mkdtemp(prefix="mc4-ap8-independent-replay-"))
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
using M=uint32_t;
using Rows=array<M,25>;
struct Graph { Rows blue{},red{}; };
M bit(int i){return M(1)<<i;}
M firstn(int n){return bit(n)-1;}
M between(int a,int b){return firstn(b)^firstn(a+1);}
int first(M s){return __builtin_ctz(s);}
int last(M s){return 31-__builtin_clz(s);}
int count(M s){return __builtin_popcount(s);}
void link(Rows& r,int a,int b){r[a]|=bit(b);r[b]|=bit(a);}
int p;
constexpr int N=25;
const M ALL=firstn(N);

// A candidate at walk position t does not itself need to be blue.
// Prefix and suffix are computed separately. Intersect them only at the
// candidate edge; the already-used outer vertices cannot meet the tail.
Rows blocking(const Rows& blue,int n){
 Rows upper{},next{},hit{},prefix{};
 array<Rows,8> suffix{};
 for(int i=0;i<n;i++)upper[i]=firstn(n)^firstn(i+1);
 suffix[7]=upper;
 for(int t=6;t>0;--t){
  M acc=0;
  for(int i=n-1;i>=0;--i){
   M s=blue[i]&suffix[t+1][i];
   if(t&1){suffix[t][i]=acc&upper[i];acc|=s;}
   else suffix[t][i]=s?(upper[i]&~firstn(first(s)+1)):0;
  }
 }
 prefix=upper;
 for(int t=1;t<=7;t++){
  M acc=0;
  for(int i=0;i<n;i++){
   hit[i]|=prefix[i]&suffix[t][i];
   M s=blue[i]&prefix[i];
   if(t&1){next[i]=acc&upper[i];acc|=s;}
   else next[i]=s?(upper[i]&firstn(last(s))):0;
  }
  prefix=next;
 }
 for(int i=0;i<n;i++)
  for(M s=hit[i]&upper[i];s;s&=s-1)hit[first(s)]|=bit(i);
 return hit;
}
void audit_blocking(){
 mt19937 gen(179);
 for(int n=8;n<=16;n++)for(int rep=0;rep<12;rep++){
  Rows blue{},direct{};
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
   if(int(gen()%11)<rep)link(blue,i,j);
  for(M s=0;s<bit(n);s++)if(count(s)==8){
   int v[8],k=0;
   for(M q=s;q;q&=q-1)v[k++]=first(q);
   const int ord[]={0,7,1,6,2,5,3,4};
   int bad=0,which=-1;
   for(int t=0;t<7;t++)if(!(blue[v[ord[t]]]&bit(v[ord[t+1]]))){bad++;which=t;}
   if(bad<=1)for(int t=0;t<7;t++)if(!bad||which==t)link(direct,v[ord[t]],v[ord[t+1]]);
  }
  if(direct!=blocking(blue,n))abort();
 }
}

// Count empty anchor slots in the six peelings on ALL possibly blue
// edges. Successive remaining graphs are monotone in the input graph.
int hole_bound(const Rows& red){
 Rows a{};
 for(int i=0;i<N;i++)a[i]=ALL&~(red[i]|bit(i));
 int holes=0,low=0,high=N-1;
 for(int pass=0;pass<6;pass++){
  if(!(pass&1)){
   for(int j=low+1;j<=high;j++){
    M z=a[j]&(firstn(j)^firstn(low));
    if(!z)holes++;
    else {int i=first(z);a[j]&=~bit(i);a[i]&=~bit(j);}
   }
   low++;
  }else{
   for(int i=low;i<high;i++){
    M z=a[i]&(firstn(high+1)^firstn(i+1));
    if(!z)holes++;
    else {int j=last(z);a[i]&=~bit(j);a[j]&=~bit(i);}
   }
   high--;
  }
 }
 return holes;
}

bool propagate(Graph &g,int n){
 const M all=firstn(n);
 for(;;){
  Graph old=g;
  // For each diagonal and each occupied side, forbid an opposite
  // common red neighbour. Synchronous updates, unlike the producer.
  Rows force{};
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   M inner=between(i,j),outer=all&~(inner|bit(i)|bit(j));
   M common=g.red[i]&g.red[j];
   if((common&inner)&&(common&outer))return false;
   M excluded=(common&inner)?outer:(common&outer)?inner:0;
   force[i]|=excluded&g.red[j];force[j]|=excluded&g.red[i];
  }
  for(int i=0;i<n;i++)for(M z=force[i];z;z&=z-1)link(g.blue,i,first(z));
  Rows mustred=blocking(g.blue,n);
  int lb[25]{},spent=0;
  for(int i=0;i<n;i++){
   g.red[i]|=mustred[i];
   if((g.red[i]&g.blue[i])||count(g.red[i])>14)return false;
   lb[i]=max(0,count(g.blue[i])-10);spent+=lb[i];
  }
  if(spent>8)return false;
  if(n==25){
   Rows possible{};
   for(int i=0;i<n;i++)possible[i]=all&~(bit(i)|g.red[i]);
   Rows canblock=blocking(possible,n);
   for(int i=0;i<n;i++){
    M exempt=i==24?firstn(p):i<p?bit(24):0;
    g.blue[i]|=all&~(exempt|canblock[i]|bit(i));
   }
   int left=8-2*hole_bound(g.red)-spent;
   if(left<0)return false;
   for(int i=0;i<n;i++){
    int mx=10+lb[i]+left;
    if((g.red[i]&g.blue[i])||count(g.blue[i])>mx)return false;
    M undecided=all&~(bit(i)|g.blue[i]|g.red[i]);
    if(count(g.blue[i])==mx)
     for(M z=undecided;z;z&=z-1)link(g.red,i,first(z));
    if(count(g.red[i])==14)
     for(M z=undecided;z;z&=z-1)link(g.blue,i,first(z));
   }
  }
  // Opposite degree bounds can colour the same edge differently.
  // Never allow an inconsistent final fixed point.
  for(int i=0;i<n;i++)if(g.blue[i]&g.red[i])return false;
  if(g.red==old.red&&g.blue==old.blue)return true;
 }
}

struct Candidate { Graph forced; M clique; };
array<vector<Candidate>,25> candidates;
Graph base;
struct Extension {bool allowed=false;M blue=0,red=0;};
void generate(){
 // There is no reason to guess colours on edges that cannot be any
 // one of the seven ranked edges, in a maximum-blue branch solution.
 Rows complete{};
 for(int i=0;i<N;i++)complete[i]=ALL^bit(i);
 Rows usable=blocking(complete,N);
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)
  if(!(usable[i]&bit(j))&&!(j==24&&i<p))link(base.blue,i,j);
 link(base.blue,p,24);
 for(int i=0;i<p;i++){link(base.red,i,24);link(base.blue,i,p);}

 for(int h=1;h<=13;h++)for(M word=0;word<bit(14);word++){
  if(count(word)!=7)continue;
  const M same=(word&bit(13))?word:(firstn(14)^word);
  int anchor=first(same)+(first(same)>=h);
  if(anchor>p)continue;
  Graph small;
  for(int a=0;a<15;a++)for(int b=a+1;b<15;b++){
   if(a==h||b==h){link(small.red,a,b);continue;}
   int i=a-(a>h),j=b-(b>h);
   if(a<h&&h<b)swap(i,j);
   if(!(word&bit(i))||(word&bit(j)))link(small.blue,a,b);
  }
  if(!propagate(small,15))continue;
  Extension ext[15][2];
  for(int gap=0;gap<15;gap++)for(int side=0;side<2;side++){
   auto up=[gap](int i){return i+(i>=gap);};
   Graph test;
   for(int i=0;i<15;i++)for(int j=i+1;j<15;j++){
    if(small.blue[i]&bit(j))link(test.blue,up(i),up(j));
    if(small.red[i]&bit(j))link(test.red,up(i),up(j));
   }
   link(test.blue,up(h),gap);
   M inside=between(min(up(h),gap),max(up(h),gap));
   for(int i=0;i<15;i++)if(i!=h && bool(inside&bit(up(i)))!=bool(side))
    link(test.blue,up(i),gap);
   auto &e=ext[gap][side];
   if(!(e.allowed=propagate(test,16)))continue;
   for(int i=0;i<15;i++){
    if(test.red[gap]&bit(up(i)))e.red|=bit(i);
    if(test.blue[gap]&bit(up(i)))e.blue|=bit(i);
   }
  }
  array<int,15> label{};
  auto place=[&](auto&& self,int t,int lo)->void {
   if(t<15){
    int a=lo,b=25-(15-t);
    if(t==anchor){a=max(a,p);b=min(b,p);}
    if(t==14)a=max(a,24);
    if(!ext[t][0].allowed&&!ext[t][1].allowed)b=min(b,lo);
    for(int j=a;j<=b;j++){
     if(t!=anchor&&j==p)continue;
     if(t<anchor&&j>=p)continue;
     if(t<h&&j>=19)continue;
     if(t==h){
      if(j<=p||j>=19||(base.blue[j]&(bit(24)|bit(p))))continue;
      bool bad=false;for(int u=0;u<t;u++)bad|=bool(base.blue[j]&bit(label[u]));
      if(bad)continue;
     }
     if(t>h&&(base.blue[label[h]]&bit(j)))continue;
     label[t]=j;self(self,t+1,j+1);
    }
    return;
   }
   auto lift=[&](M z){M r=0;for(;z;z&=z-1)r|=bit(label[first(z)]);return r;};
   Graph g=base;M clique=0;
   for(int i=0;i<15;i++){
    g.red[label[i]]|=lift(small.red[i]);g.blue[label[i]]|=lift(small.blue[i]);
    if(i!=h&&(same&bit(i-(i>h))))clique|=bit(label[i]);
   }
   for(int i=0;i<15;i++)for(int x=i?label[i-1]+1:0;x<label[i];x++){
    bool allowed=false;M red=ALL,blue=ALL;
    for(auto const& e:ext[i])if(e.allowed){
     M r=lift(e.red),b=lift(e.blue);
     if((r&g.blue[x])||(b&g.red[x]))continue;
     allowed=true;red&=r;blue&=b;
    }
    if(!allowed)return;
    for(M a=red;a;a&=a-1)link(g.red,x,first(a));
    for(M a=blue;a;a&=a-1)link(g.blue,x,first(a));
   }
   if(!propagate(g,N))return;
   int possible=0;
   for(int i=p+1;i<19;i++)
    possible+=count(g.blue[i])<=10&&!(g.blue[i]&(bit(24)|bit(p)));
   if(possible<6+2*hole_bound(g.red))return;
   candidates[label[h]].push_back({g,clique});
  };
  place(place,0,0);
 }
}

using Lists=array<vector<int>,25>;
bool fits(const Graph&a,const Graph&b){
 for(int i=0;i<N;i++)if((a.blue[i]&b.red[i])||(a.red[i]&b.blue[i]))return false;
 return true;
}
bool bill_ok(const Graph&g,M possible,int holes){
 int need=0,prepaid=0,unassigned=0;
 for(int i=0;i<24;i++){
  int floor=max(0,count(g.blue[i])-10);
  if(g.red[24]&bit(i)){if(!(possible&bit(i)))floor=max(1,floor);}
  else if(!(g.blue[24]&bit(i))){
   unassigned++;
   if(floor||(possible&bit(i)))prepaid++;
  }
  need+=floor;
 }
 int fixed=count(g.red[24]);
 for(int extra=0;extra<=unassigned&&fixed+extra<=14;extra++){
  int bill=2*holes+14-fixed-extra+need+max(0,extra-prepaid);
  if(bill<=8)return true;
 }
 return false;
}
FILE *out;
long long visits=0,contradictions=0,unaffordable=0,splits=0,edges=0;
void emit(int32_t v){
 if(fwrite(&v,4,1,out)!=1)abort();
}
void replay(Graph g,const Lists &input,M chosen,M absent){
 visits++;
 if(!propagate(g,N)){contradictions++;emit(-1);return;}
 Lists children;
 M possible=chosen;
 int pivot=-1,best=1000000000;
 for(int i=p+1;i<19;i++){
  if((chosen|absent)&bit(i))continue;
  if(count(g.blue[i])>10||(g.blue[i]&(bit(24)|bit(p))))continue;
  for(int k:input[i])if(fits(g,candidates[i][k].forced))children[i].push_back(k);
  if(children[i].empty())continue;
  possible|=bit(i);
  int score=children[i].size()+((g.red[24]&bit(i))?0:100000);
  if(score<best){best=score;pivot=i;}
 }
 if(!bill_ok(g,possible,hole_bound(g.red))){unaffordable++;emit(-2);return;}
 if(pivot>=0){
  splits++;emit(100+pivot);emit(children[pivot].size());
  replay(g,children,chosen,absent|bit(pivot));
  for(int k:children[pivot]){
   emit(k);Graph u=g;const Graph&f=candidates[pivot][k].forced;
   for(int i=0;i<N;i++){u.red[i]|=f.red[i];u.blue[i]|=f.blue[i];}
   replay(u,children,chosen|bit(pivot),absent);
  }
  return;
 }
 int m=26,a=-1,b=-1;
 for(int i=0;i<N;i++){
  M q=ALL&~(g.red[i]|g.blue[i]|bit(i));
  if(q&&count(q)<m){m=count(q);a=i;b=first(q);}
 }
 if(a<0){fprintf(stderr,"unrefuted complete colouring\n");exit(3);}
 edges++;emit(1000+25*a+b);
 Graph u=g;link(u.blue,a,b);replay(u,children,chosen,absent);
 link(g.red,a,b);replay(g,children,chosen,absent);
}
int main(int argc,char**argv){
 p=atoi(argv[1])-1;audit_blocking();generate();
 Lists initial;int total=0;
 for(int v=0;v<N;v++)for(size_t k=0;k<candidates[v].size();k++){
  initial[v].push_back(k);total++;
 }
 printf("p=%d independently generated %d stars\n",p+1,total);fflush(stdout);
 out=fopen(argv[2],"wb");if(!out)return 2;
 replay(base,initial,0,0);fclose(out);
 printf("p=%d nodes=%lld closure=%lld degree=%lld star-splits=%lld edge-splits=%lld\n",
        p+1,visits,contradictions,unaffordable,splits,edges);
}
'''
(work/"replay.cc").write_text(src)
exe=work/"replay"
subprocess.run([shutil.which("c++") or "g++","-O3","-march=native","-std=c++17",
                str(work/"replay.cc"),"-o",str(exe)],check=True)
expected={2:"7e91fcd701afed5dd059455024d33a0d800f5c797d9baf184804dadbfe526624",
          1:"7e5c6d1430b97acfed32cc18e564bf86dba5df5367ac8635a03e5da44b340451"}
print("Artifacts:",work,"verifier SHA256:",hashlib.sha256(src.encode()).hexdigest(),flush=True)
start=monotonic()
for p in (2,1):
    path=work/f"p{p}.tree"
    subprocess.run([str(exe),str(p),str(path)],check=True,timeout=125)
    with path.open("rb") as f: digest=hashlib.file_digest(f,"sha256").hexdigest()
    print("p",p,"retained bytes",path.stat().st_size,"SHA256",digest,
          "matches original proof:",digest==expected[p],"elapsed",round(monotonic()-start,1),flush=True)
    assert digest==expected[p], "Independent tree differs: investigate before certifying"
```
