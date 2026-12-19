```python
from itertools import combinations, permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Tallest height 10: the complement of a tallest plane has budget 3.
# At most one pure exterior line can have b>=2: two disjoint ones
# overpack [0,E] together with T; two intersecting ones span a plane
# meeting T in at most one point, where their sum would exceed 3.
# At each point of T there is at most one crossing line of height >=2.
def mask(s): return sum(1<<(int(c)-1) for c in s)
def sub(s,t): return s&t==s
p=[1<<i for i in range(8)]
L=[s|t for s,t in combinations(p,2)]
pairs=list(map(mask,("15","26","37","48")))
quad={s|t for s,t in combinations(pairs,2)}-{mask("1357")}
H=sorted(quad|{sum(t) for t in combinations(p,3) if not any(sub(sum(t),h) for h in quad)})
def image(s,f):return sum(1<<f[i] for i in range(8) if s>>i&1)
aut=[{s:image(s,f) for s in L+H} for f in permutations(range(8))
     if {image(s,f) for s in quad}==quad]
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>
#include <set>
#include <climits>
using namespace std;
using A=array<int,28>; using X=array<int,6>;
int T,l[28],h[41],ib[28],k[28],b[28],nh,ig[41],s2[41],sB2[41],lb0[41],lb1[41];
vector<int> in,out,pt,hs[28],ed[41],grp[6],small[256],ext[256];
vector<vector<int>> pk[41],opts,stab;
struct Wit{int d;array<int,256> cap;};vector<Wit> W;
vector<X> xs,good;
long long raw,orb,proj,roots,negative,joint,bestV=-1000000;int bestP=INT_MAX;
int example[28]; X exampleX{};
int c2(int t){return t*(t-1)/2;}int c3(int t){return t*(t-1)*(t-2)/6;}
int cube(int t){return t*t*t;}
bool subset(int s,int t){return (s&t)==s;}
void buildX(int j,X x){
 if(j==(int)in.size()){xs.push_back(x);return;}
 int L=l[in[j]],M=10;
 for(int q:pt)if(L&q){int load=0;for(int a=0;a<j;a++)if(l[in[a]]&q)load+=x[a];M=min(M,10-load);}
 for(int a=0;a<j;a++)if(!(l[in[a]]&L))M=min(M,10-x[a]);
 for(int t=0;t<=M;t++){x[j]=t;buildX(j+1,x);}
}
void weights(int j,int left,int d,array<int,8> y){
 if(j+1==(int)out.size()){
  y[j]=left;Wit w{};w.d=d;
  for(int s=0;s<256;s++){int z=0;for(int i=0;i<(int)out.size();i++)if(s&out[i])z+=y[i];w.cap[s]=z/d;}
  W.push_back(w);return;
 }
 for(int z=0;z<=left;z++){y[j]=z;weights(j+1,left-z,d,y);}
}
const pair<int,int> dir[]={{0,1},{1,0},{1,12},{1,9},{1,15},{1,7},{1,20},{1,5}};
const int ND=sizeof(dir)/sizeof(dir[0]),bad=-10000000;
struct Bound{int K,tab[6][11];};Bound bound[ND];
void evaluate(){
 raw++;
 for(auto&f:stab){
  bool less=false;
  for(int j=0;j<28;j++)if(b[f[j]]!=b[j]){less=b[f[j]]<b[j];break;}
  if(less)return;
 }
 orb++;
 for(int f=0;f<41;f++){
  s2[f]=sB2[f]=lb0[f]=lb1[f]=0;
  if(h[f]==T)continue;
  for(int i:ed[f]){s2[f]+=c2(b[i]);sB2[f]+=b[i]*b[i];}
  for(auto&A:pk[f]){
   bool x=false;int z=0;
   for(int i:A){if(ib[i]>=0)x=true;else z+=b[i];}
   if(x)lb1[f]=max(lb1[f],z);else lb0[f]=max(lb0[f],z);
  }
  if(ig[f]<0 && lb0[f]>3)return;
 }
 for(int a=0;a<(int)in.size();a++){int n=0;for(int f:grp[a])n+=lb1[f];if(n>3)return;}
 vector<vector<const Wit*>> witness;
 vector<int> groups={0};groups.insert(groups.end(),pt.begin(),pt.end());
 for(int U:groups){
  vector<const Wit*> ok;
  for(auto&w:W){
   bool yes=true;
   for(int i:ext[U])if(w.cap[l[i]]<b[i]){yes=false;break;}
   if(yes)for(int f:small[U])if(w.cap[h[f]]<lb0[f]){yes=false;break;}
   if(yes)ok.push_back(&w);
  }
  if(ok.empty())return;
  witness.push_back(move(ok));
 }
 proj++;
 for(int z=0;z<ND;z++){
  auto [u,v]=dir[z];auto&B=bound[z];
  // Maximize uV-vP. Fixed exterior lines have exact affine
  // contributions; all binary exterior lines have zero Euler term.
  B.K=u*(2197-1000)-v*(220-120);
  for(int j=0;j<28;j++)if(b[j]){
   int t=b[j],n=k[j]-1;
   B.K+=u*(-39*t*t-2*n*cube(t))+v*((12+n*t)*c2(t)-n*c3(t));
  }
  for(int gi=0;gi<(int)groups.size();gi++){
   int U=groups[gi],best=bad;
   for(auto wp:witness[gi]){
    int total=0;
    for(int f:small[U]){
     int top=wp->cap[h[f]],mx=bad;
     for(int c=lb0[f];c<=top;c++)
      mx=max(mx,u*(3*sB2[f]*c-cube(c))+v*(c3(c)-s2[f]*c));
     total+=mx;
    }
    best=max(best,total);
   }
   B.K+=best;
  }
  for(int a=0;a<(int)in.size();a++)for(int x=0;x<=10;x++){
   int dp[4]={0,bad,bad,bad};
   for(int f:grp[a]){
    int lo=max(lb1[f],lb0[f]-x),hi=min(3,10-x),nn[4]={bad,bad,bad,bad};
    for(int s=0;s<=3;s++)if(dp[s]>bad)
     for(int g=lo;g<=hi&&g+s<=3;g++){
      int c=x+g;
      int val=u*(-3*x*g*g-cube(g)+3*sB2[f]*c)
             +v*(x*c2(g)+c3(g)-s2[f]*c);
      nn[s+g]=max(nn[s+g],dp[s]+val);
     }
    copy(nn,nn+4,dp);
   }
   int mx=*max_element(dp,dp+4);
   B.tab[a][x]=mx==bad?bad:mx-9*u*x*x+2*v*c2(x);
  }
 }
 for(const X&x:xs){
  int e=bound[0].K;
  for(int a=0;a<(int)in.size();a++)e+=bound[0].tab[a][x[a]];
  if(e<bad/2)continue;
  roots++;bestP=min(bestP,-e);
  if(e<1)continue;
  negative++;
  // Binary-line upper bound using actual internal heights, local
  // capacities, and the pencil inequalities delta>=0.
  int bin=0;
  for(int j=0;j<28;j++)if(ib[j]<0&&!b[j]){
   int sum=0;
   for(int f:hs[j])sum+=ig[f]<0?3:min(10,x[ig[f]]+3);
   bin+=max(0,min(k[j]-1,3*sum-39-2*(k[j]-1)));
  }
  bool ok=true;
  for(int z=1;z<ND;z++){
   auto [u,v]=dir[z];int val=bound[z].K+u*bin;
   for(int a=0;a<(int)in.size();a++)val+=bound[z].tab[a][x[a]];
   if(z==1)bestV=max(bestV,(long long)val);
   if(val<u+v){ok=false;break;}
  }
  if(ok){if(!joint){copy(b,b+28,example);exampleX=x;}joint++;}
 }
}
void extgen(int a){
 if(a==(int)opts.size()){evaluate();return;}
 extgen(a+1);
 for(int j:opts[a])for(int t=2;t<=3;t++){b[j]=t;extgen(a+1);b[j]=0;}
}
int main(){
 if(scanf("%d",&T)!=1)return 2;
 for(int &v:l)if(scanf("%d",&v)!=1)return 2;
 for(int &v:h)if(scanf("%d",&v)!=1)return 2;
 int n;if(scanf("%d",&n)!=1)return 2;stab.resize(n,vector<int>(28));
 for(auto&f:stab)for(int&i:f)if(scanf("%d",&i)!=1)return 2;
 fill(ib,ib+28,-1);fill(ig,ig+41,-1);
 for(int q=1;q<=128;q*=2)(T&q?pt:out).push_back(q);
 for(int i=0;i<28;i++){
  if(subset(l[i],T)){ib[i]=in.size();in.push_back(i);}
  else ext[T&l[i]].push_back(i);
 }
 opts.push_back(ext[0]);for(int q:pt)opts.push_back(ext[q]);
 for(int f=0;f<41;f++){
  for(int i=0;i<28;i++)if(subset(l[i],h[f])){
   hs[i].push_back(f);ed[f].push_back(i);k[i]++;
   if(h[f]!=T&&ib[i]>=0)ig[f]=ib[i];
  }
  if(h[f]==T)continue;
  if(ig[f]>=0)grp[ig[f]].push_back(f);else small[h[f]&T].push_back(f);
  for(int q=1;q<=128;q*=2)if(q&h[f]){
   vector<int>A;for(int i:ed[f])if(l[i]&q)A.push_back(i);pk[f].push_back(A);
  }
  for(int i:ed[f])for(int j:ed[f])if(i<j&&!(l[i]&l[j]))pk[f].push_back({i,j});
 }
 // In <=5 exterior coordinates choose a vertex of the normalized
 // weight polytope, eliminating the last coordinate. Its active rows
 // are signed 0/1 vectors in dimension <=4; determinants are <=3.
 for(int d=1;d<=(out.size()==5?3:2);d++)weights(0,3*d,d,{});
 buildX(0,{});extgen(0);
 printf("raw=%lld canonical=%lld witnessProjections=%lld feasibleInternalPairs=%lld negativeEulerBound=%lld jointOpen=%lld minPBound=%d maxVBoundOnNegative=%lld\n",
 raw,orb,proj,roots,negative,joint,bestP,bestV);
 if(joint){
  printf("first projected open (mask,height):");
  for(int j=0;j<28;j++){int t=ib[j]>=0?exampleX[ib[j]]:example[j];if(t)printf(" %d:%d",l[j],t);}puts("");
 }
}
'''
with TemporaryDirectory() as td:
    path=Path(td)
    (path/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    for s in ("123","124","135","2468","1256"):
        T=mask(s);G=[f for f in aut if f[T]==T]
        data=[T,*L,*H,len(G),*(L.index(f[i]) for f in G for i in L)]
        try:
            r=subprocess.run([str(path/"s")],input=" ".join(map(str,data)),text=True,
                             capture_output=True,check=True,timeout=52)
            print("m=10 T="+s,r.stdout.strip(),flush=True)
        except subprocess.TimeoutExpired:
            print("m=10 T="+s,"not completed within shard limit",flush=True)
```
