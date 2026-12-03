```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, TimeoutExpired
from shutil import which
from time import monotonic

# Complete the remaining a=10 anchors. Learn fractional packing cuts
# from the exact interval duals: a violated dual tableau supplies an
# inequality valid at every subsequent node, not just at that closure.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using A=array<int,256>;
vector<int> pt,L,H,J[256],I[256],st[256][4],dis[256],F[256],inside;
vector<A> G;
using Pack=array<int,5>;
vector<Pack> cut[256],perfect;
int a,M,K;
long long seeds=0,nodes=0,lp=0,learned=0;
int bc(int s){return __builtin_popcount((unsigned)s);}
bool sub(int x,int y){return (x&y)==x;}
int C(int x){return x*(x-1)/2;}
int T(int x){return x*(x-1)*(x-2)/6;}
void parts(int u,int mask,vector<int>&v,set<vector<int>>&out){
 if(!mask){auto w=v;sort(w.begin(),w.end());out.insert(w);return;}
 int bit=mask&-mask;if(!u)parts(u,mask^bit,v,out);
 for(int t:F[u]){int z=t^u;if(!(z&bit)||!sub(z,mask))continue;
  v.push_back(t);parts(u,mask^z,v,out);v.pop_back();}
}
void init(){
 for(int p=1;p<256;p*=2)pt.push_back(p);
 for(int x:{17,34,68,136})for(int y:{17,34,68,136})if(x<y&&(x|y)!=85)H.push_back(x|y);
 for(int x=1;x<256;x++){
  if(bc(x)==2)L.push_back(x);
  if(bc(x)==3&&none_of(H.begin(),H.end(),[&](int h){return sub(x,h);}))H.push_back(x);}
 sort(H.begin(),H.end());assert(H.size()==41);
 for(int h:H){
  if(sub(h,85))inside.push_back(h);
  for(int l:L)if(sub(l,h)){
   I[l].push_back(h);J[h].push_back(l);
   if(bc(h)==4&&l<(h^l))dis[h].push_back(l);}
  int i=0;for(int p:pt)if(p&h){for(int l:J[h])if(l&p)st[h][i].push_back(l);i++;}}
 for(int u:{0,1,2,4,8,16,32,64,128}){
  for(int l:L)if(sub(u,l))F[u].push_back(l);
  for(int h:H)if(sub(u,h))F[u].push_back(h);}
 for(int h:H){
  vector<int> v;set<vector<int>> all;
  for(int u:{0,1,2,4,8,16,32,64,128})if(sub(u,h))parts(u,255^h,v,all);
  for(auto&t:all){
   bool keep=true;for(auto&j:all)if(j.size()>t.size()&&includes(j.begin(),j.end(),t.begin(),t.end())){keep=false;break;}
   if(keep){Pack p{};assert(t.size()<=5);for(size_t i=0;i<t.size();i++)p.at(i)=t[i];cut[h].push_back(p);}}}
 vector<int> v;set<vector<int>> all;parts(0,255,v,all);
 for(auto&t:all)if(t.size()==4){Pack p{};for(int i=0;i<4;i++)p[i]=t[i];perfect.push_back(p);}
 array<int,4> perm{0,1,2,3};do{
  if(perm[0]%2||perm[2]%2)continue;
  for(int fl=0;fl<16;fl++){A g{};for(int s=1;s<256;s++){int i=__builtin_ctz(s);
   g[s]=g[s&(s-1)]|(1<<(perm[i%4]+4*((i/4)^((fl>>(i%4))&1))));}
   if(g[K]==K)G.push_back(g);}
 }while(next_permutation(perm.begin(),perm.end()));
}
int val(const A&s,const Pack&t){return s[t[0]]+s[t[1]]+s[t[2]]+s[t[3]]+s[t[4]];}
int local(int h,const A&s){
 int v=0;for(int i=0;i<bc(h);i++){int n=0;for(int l:st[h][i])n+=s[l];v=max(v,n);}
 for(int l:dis[h])v=max(v,s[l]+s[h^l]);return v;
}
pair<int,int> vp(const A&s){
 int v=a*a*a,p=T(a-1);for(int h:H){int c=s[h];v-=c*c*c;p-=T(c);}
 for(int l:L)if(int b=s[l]){int k=I[l].size(),d=a+(k-1)*b;for(int h:I[l])d-=s[h];
  v+=(k-1)*b*b*b-3*d*b*b;p+=(k-1)*T(b)+(1-d)*C(b);}
 return {v,p};
}
bool close(A&s,const A&cap,const A*B){
 bool more;do{
  more=false;for(int h:H){
   int v=max(s[h],local(h,s));if(v>cap[h])return false;more|=v>s[h];s[h]=v;}
  for(int l:L){int k=I[l].size(),t=-a;for(int h:I[l])t+=s[h];
   if(t>(k-1)*s[l]){
    s[l]=(t+k-2)/(k-1);more=true;
    if(s[l]>M||(!sub(l,K)&&s[l]>a-M)||(B&&s[l]>max(1,(*B)[l])))return false;}}
 }while(more);
 int b1=0,b2=0;for(int l:L){int y=s[l];if(y>b1){b2=b1;b1=y;}else b2=max(b2,y);}
 if(b1+b2>=a)return false;
 for(int p:pt){int z=0;for(int q:pt)if(q!=p)z+=s[p|q];if(z>a)return false;}
 for(auto&t:cut[K])if(val(s,t)>a-M)return false;
 return vp(s).first>0;
}
struct Ine{int den=0,n=0;int t[8]={},c[8]={};};
array<Ine,64> recent;int cur=0;
bool bounds(const A&s,const A&B,A&cap){
 for(const auto&y:recent)if(y.n){
  int rem=a*y.den;for(int i=0;i<y.n;i++)rem-=y.c[i]*s[y.t[i]];
  if(rem<0)return false;
  for(int i=0;i<y.n;i++)if(bc(y.t[i])>2)
   cap[y.t[i]]=min(cap[y.t[i]],s[y.t[i]]+rem/y.c[i]);}
 for(auto&t:perfect)if(val(s,t)>a)return false;
 for(int h:H){int lim=cap[h];for(auto&t:cut[h])lim=min(lim,a-val(s,t));
  if(lim<s[h])return false;cap[h]=lim;}
 for(int l:L){
  int k=I[l].size(),b=max(1,B[l]),rem=a+(k-1)*b,first=0,second=0;
  for(int h:I[l]){int v=s[h];rem-=v;if(v>first){second=first;first=v;}else second=max(second,v);}
  if(rem<0)return false;
  for(int h:I[l]){cap[h]=min({cap[h],s[h]+rem,a+b-(s[h]==first?second:first)});
   if(cap[h]<s[h])return false;}}
 return any_of(inside.begin(),inside.end(),[&](int h){return cap[h]>0;});
}
bool top(const A&s,int u){
 vector<int> ps,f;for(int p:pt)if(p!=u)ps.push_back(p);for(int t:F[u])if(s[t])f.push_back(t);
 int r=ps.size(),n=r+f.size(),bas[8];long long d[9][80]={},den=1;
 for(int i=0;i<r;i++){for(int j=0;j<(int)f.size();j++)d[i][j]=(ps[i]&f[j])!=0;
  bas[i]=f.size()+i;d[i][bas[i]]=d[i][n]=1;}
 for(int j=0;j<(int)f.size();j++)d[r][j]=-s[f[j]];
 while(d[r][n]<=den*a){
  int j=0;while(j<n&&d[r][j]>=0)j++;if(j==n)return true;int b=-1;
  for(int i=0;i<r;i++)if(d[i][j]>0&&(b<0||d[i][n]*d[b][j]<d[b][n]*d[i][j]||
   (d[i][n]*d[b][j]==d[b][n]*d[i][j]&&bas[i]<bas[b])))b=i;
  assert(b>=0);long long pivot=d[b][j];
  for(int i=0;i<=r;i++)if(i!=b){long long x=d[i][j];
   for(int k=0;k<=n;k++){long long t=pivot*d[i][k]-x*d[b][k];assert(t%den==0);d[i][k]=t/den;}}
  den=pivot;bas[b]=j;}
 Ine y;y.den=den;int obj=0;A load{};
 for(int i=0;i<r;i++)if(bas[i]<(int)f.size()&&d[i][n]){
  int v=d[i][n],t=f[bas[i]];assert(v>0);y.c[y.n]=v;y.t[y.n++]=t;
  obj+=v*s[t];for(int p:ps)if(p&t)load[p]+=v;}
 assert(obj==d[r][n]&&obj>a*y.den);for(int p:ps)assert(load[p]<=y.den);
 recent[cur++%recent.size()]=y;learned++;return false;
}
struct Cell{int w=0,u=0;};using Tab=array<Cell,18>;
map<long long,Tab> memo;
const Tab& opts(int h,const A&s,const A&live){
 long long key=bc(h);for(int l:J[h])key=key*20+(s[l]?s[l]+1:live[l]);
 auto it=memo.find(key);if(it!=memo.end())return it->second;
 A q=s;vector<int> fr;for(int l:J[h])if(live[l])fr.push_back(l);
 int light[18]={},lo=local(h,s);
 for(int t=0;t<(1<<(int)fr.size());t++){
  for(int j=0;j<(int)fr.size();j++)q[fr[j]]=(t>>j)&1;
  int c=local(h,q);if(c<=M)light[c]=max(light[c],bc(t));}
 Tab tab;
 for(int c=lo;c<=M;c++){
  if(c)light[c]=max(light[c],light[c-1]);int w=T(c),u=c*c*c-light[c];
  for(int l:J[h])if(int b=s[l]){w-=T(b)+(c-b)*C(b);u-=3*c*b*b-2*b*b*b;}
  tab[c]={w,u};if(c>lo)assert(w>=tab[c-1].w);}
 return memo.emplace(key,tab).first->second;
}
void branch(const A&s,const A&B,A cap){
 nodes++;if(!bounds(s,B,cap))return;auto [v,p]=vp(s);
 if(p<0){
  lp++;for(int u:{0,1,2,4,8,16,32,64,128})if(!top(s,u))return;
  if(none_of(inside.begin(),inside.end(),[&](int h){return s[h]>0;})){
   for(int h:inside)if(cap[h]){A t=s;t[h]=1;if(close(t,cap,&B))branch(t,B,cap);cap[h]=0;}return;}
  cout<<"HIT a,V,P "<<a<<" "<<v<<" "<<p<<" heights";
  for(int f:F[0])if(s[f])cout<<" "<<f<<":"<<s[f];cout<<endl;exit(42);}
 int need=p+1,avail=0,budget=a*a*a,score=-1,pick=0;
 A live{};for(int l:L){
  if(int b=s[l])budget-=3*a*b*b-2*b*b*b;
  else{int k=I[l].size(),gain=-3*a-2*(k-1);for(int h:I[l])gain+=3*cap[h];live[l]=gain>0;}}
 const Tab*tabs[41];int nt=0,low[41],high[41];
 for(int h:H){
  const auto&t=opts(h,s,live);int lo=s[h],hi=cap[h],range=t[hi].w-t[lo].w;avail+=range;
  if(!range){int u=t[lo].u;for(int i=lo+1;i<=hi;i++)u=min(u,t[i].u);budget-=u;continue;}
  int rate=range*100/(1+hi-lo);if(rate>score){pick=h;score=rate;}
  tabs[nt]=&t;low[nt]=lo;high[nt++]=hi;}
 if(avail<need)return;
 for(int lam:{10,14,18,24,32}){
  int cost=lam*need;
  for(int j=0;j<nt;j++){const auto&t=*tabs[j];int lo=low[j],hi=high[j],v=t[lo].u;
   for(int k=lo+1;k<=hi;k++)v=min(v,t[k].u-lam*(t[k].w-t[lo].w));cost+=v;}
  if(cost>=budget)return;}
 vector<int>d(need+1,10000000),e(d);d[0]=0;
 for(int j=0;j<nt;j++){const auto&t=*tabs[j];int lo=low[j],hi=high[j];
  fill(e.begin(),e.end(),10000000);
  for(int i=0;i<=need;i++)if(d[i]<10000000)for(int k=lo;k<=hi;k++){
   int q=min(need,i+t[k].w-t[lo].w);e[q]=min(e[q],d[i]+t[k].u);}d.swap(e);}
 if(d[need]>=budget)return;
 if(nodes%6==0)for(int u:{0,1,2,4,8,16,32,64,128})if(!top(s,u))return;
 assert(pick);const auto&t=opts(pick,s,live);
 for(int hi=cap[pick];hi>=s[pick];){
  int lo=hi;while(lo>s[pick]&&t[lo-1].w==t[hi].w)lo--;
  A q=s,c=cap;q[pick]=lo;c[pick]=hi;if(close(q,c,&B))branch(q,B,c);hi=lo-1;}
}
bool canon(const A&B){for(auto&g:G)for(int l:L)if(B[l]!=B[g[l]]){
 if(B[l]<B[g[l]])return false;break;}return true;}
void dfs(const A&s,A&B,const A&cap,int next,int n){
 bool fixed=true;for(int i=0;i<(int)L.size();i++)if(s[L[i]]>max(1,B[L[i]])){
  if(i<next)return;fixed=false;}
 if(fixed&&n){seeds++;branch(s,B,cap);}
 for(int i=next;i<(int)L.size();i++){int l=L[i];
  for(int b=max(2,s[l]);b<=(sub(l,K)?M:min(M,a-M));b++){
   B[l]=b;if(canon(B)){A q=s;q[l]=b;if(close(q,cap,nullptr))dfs(q,B,cap,i+1,n+1);}B[l]=0;
  }if(s[l]>1&&!B[l])break;}
}
int main(int argc,char**argv){
 a=atoi(argv[1]);M=atoi(argv[2]);K=atoi(argv[3]);assert(M<18);init();
 A s{},B{},cap{};s[K]=M;cap.fill(M);assert(close(s,cap,nullptr));dfs(s,B,cap,0,0);
 cout<<a<<" "<<M<<" "<<K<<" complete: supports "<<seeds<<" branches "<<nodes
     <<" negative closures reaching LP "<<lp<<" validated duals "<<learned<<endl;
}
'''
start=monotonic()
with TemporaryDirectory() as td:
    path=Path(td)/"test.cpp"; exe=Path(td)/"test"
    path.write_text(src)
    run([which("g++") or "clang++","-std=c++17","-O3","-march=native",
         str(path),"-o",str(exe)],check=True,capture_output=True)
    ks=(7,11,21,51,170)
    jobs=[(10,6,k) for k in ks[3:]]+[(10,m,k) for m in (7,8) for k in ks]
    jobs += [(11,m,k) for m in (2,3,9,8,4,7,5,6) for k in ks]
    for a,m,k in jobs:
        remaining=270-(monotonic()-start)
        if remaining<1:break
        try:r=run([str(exe),str(a),str(m),str(k)],text=True,capture_output=True,timeout=remaining)
        except TimeoutExpired:
            print("unfinished",a,m,k,flush=True)
            break
        print(r.stdout.strip(),"seconds",round(monotonic()-start,1),flush=True)
        if r.returncode==42:break
        assert r.returncode==0,r.stderr
```
