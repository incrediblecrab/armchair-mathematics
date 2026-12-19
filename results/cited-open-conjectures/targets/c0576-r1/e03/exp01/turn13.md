```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, TimeoutExpired
from shutil import which
from time import monotonic

# Finish the first open a, starting with its middle plane heights.
# Every integral packing on [u,E] that uses H yields c_H <= a minus
# the maximum packing on E-H. Precompute these complementary partitions.
# Charge forced light lines exactly like heavy lines in the volume DP.
# An optional light line whose best possible volume correction is <=0
# can be omitted from that upper bound (not from the nef constraints).
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <set>
#include <map>
#include <cstdlib>
using namespace std;
using A=array<int,256>;
vector<int> pt,L,H,J[256],I[256],star[256][4],dis[256];
vector<A> G;
int a,M,K;
int bc(int s){return __builtin_popcount((unsigned)s);}
bool sub(int x,int y){return (x&y)==x;}
int C(int x){return x*(x-1)/2;}
int T(int x){return x*(x-1)*(x-2)/6;}
long long seeds=0,nodes=0,lp=0,fail=0;
struct Pack{unsigned char f[5]{};};
vector<Pack> cuts[256],emptycuts;
vector<int> pieces(int u){
 vector<int> v;
 for(int f:L)if(sub(u,f))v.push_back(f);
 for(int f:H)if(sub(u,f))v.push_back(f);
 return v;
}
void partitions(int u,int mask,const vector<int>&fs,vector<int>&v,set<vector<int>>&out){
 if(!mask){auto w=v;sort(w.begin(),w.end());out.insert(w);return;}
 int bit=mask&-mask;
 if(!u)partitions(u,mask^bit,fs,v,out);
 for(int f:fs){int t=f^u;if(!(t&bit)||!sub(t,mask))continue;
  v.push_back(f);partitions(u,mask^t,fs,v,out);v.pop_back();}
}
void initcuts(){
 for(int h:H){
  set<vector<int>> all;vector<int> v;
  for(int u:{0,1,2,4,8,16,32,64,128})if(sub(u,h))
   partitions(u,255^h,pieces(u),v,all);
  for(auto &t:all){
   bool redundant=false;
   for(auto &j:all)if(j.size()>t.size()&&includes(j.begin(),j.end(),t.begin(),t.end())){redundant=true;break;}
   if(!redundant){Pack p;assert(t.size()<=5);copy(t.begin(),t.end(),p.f);cuts[h].push_back(p);}
  }
 }
 set<vector<int>> all;vector<int> v;partitions(0,255,L,v,all);
 for(auto &t:all)if(t.size()==4){Pack p;copy(t.begin(),t.end(),p.f);emptycuts.push_back(p);}
}
int val(const A&s,Pack p){return s[p.f[0]]+s[p.f[1]]+s[p.f[2]]+s[p.f[3]]+s[p.f[4]];}
int local(int h,const A&s){
 int v=0;
 for(int i=0;i<bc(h);i++){int t=0;for(int l:star[h][i])t+=s[l];v=max(v,t);}
 for(int l:dis[h])v=max(v,s[l]+s[h^l]);return v;
}
pair<int,int> vp(const A&s){
 int v=a*a*a,p=T(a-1);
 for(int h:H){int c=s[h];v-=c*c*c;p-=T(c);}
 for(int l:L){int b=s[l];if(!b)continue;int k=I[l].size(),d=a+(k-1)*b;
  for(int h:I[l])d-=s[h];
  v+=(k-1)*b*b*b-3*d*b*b;p+=(k-1)*T(b)+(1-d)*C(b);
 }return {v,p};
}
bool close(A&s,const A&cap,const A*B){
 bool again;
 do{
  again=false;
  for(int h:H){int n=local(h,s);if(n>s[h]){s[h]=n;again=true;}
   if(s[h]>cap[h])return false;}
  for(int l:L){int k=I[l].size(),t=-a;for(int h:I[l])t+=s[h];
   if(t>(k-1)*s[l]){
    s[l]=(t+k-2)/(k-1);again=true;
    if(s[l]>M||(!sub(l,K)&&s[l]>a-M)||(B&&s[l]>max(1,(*B)[l])))return false;
   }}
 }while(again);
 int b1=0,b2=0;for(int l:L){int t=s[l];if(t>b1){b2=b1;b1=t;}else b2=max(b2,t);}
 if(b1+b2>=a)return false;
 for(int p:pt){int t=0;for(int q:pt)if(p!=q)t+=s[p|q];if(t>a)return false;}
 for(auto t:cuts[K])if(val(s,t)>a-M)return false;
 return vp(s).first>0;
}
bool bounds(const A&s,const A&B,A&cap){
 for(auto t:emptycuts)if(val(s,t)>a)return false;
 for(int h:H){
  int lim=cap[h];
  for(auto t:cuts[h])lim=min(lim,a-val(s,t));
  if(lim<s[h])return false;
  cap[h]=lim;
 }
 for(int l:L){
  int k=I[l].size(),b=max(1,B[l]),rem=a+(k-1)*b;
  int largest=0,second=0;
  for(int h:I[l]){rem-=s[h];int v=s[h];if(v>largest){second=largest;largest=v;}else second=max(second,v);}
  if(rem<0)return false;
  for(int h:I[l]){
   cap[h]=min({cap[h],s[h]+rem,a+b-(s[h]==largest?second:largest)});
   if(cap[h]<s[h])return false;
  }
 }
 return true;
}
bool top(const A&s,int u){
 vector<int> ps,f;for(int p:pt)if(p!=u)ps.push_back(p);
 for(int t:pieces(u))if(s[t])f.push_back(t);
 int r=ps.size(),n=r+f.size(),bas[8];long long d[9][80]={},den=1;
 for(int i=0;i<r;i++){for(int j=0;j<(int)f.size();j++)d[i][j]=(ps[i]&f[j])!=0;
  bas[i]=f.size()+i;d[i][bas[i]]=d[i][n]=1;}
 for(int j=0;j<(int)f.size();j++)d[r][j]=-s[f[j]];
 while(d[r][n]<=a*den){
  int j=0;while(j<n&&d[r][j]>=0)j++;if(j==n)return true;
  int b=-1;
  for(int i=0;i<r;i++)if(d[i][j]>0&&(b<0||d[i][n]*d[b][j]<d[b][n]*d[i][j]||
    (d[i][n]*d[b][j]==d[b][n]*d[i][j]&&bas[i]<bas[b])))b=i;
  assert(b>=0);long long pivot=d[b][j];
  for(int i=0;i<=r;i++)if(i!=b){long long x=d[i][j];for(int k=0;k<=n;k++){
   long long z=pivot*d[i][k]-x*d[b][k];assert(z%den==0);d[i][k]=z/den;}}
  den=pivot;bas[b]=j;
 }return false;
}
struct Opt{int w=0,u=0;};
using Tab=array<Opt,20>;
map<long long,Tab> cache;
const Tab& options(int h,const A&s,const A&live){
 long long key=bc(h);
 for(int l:J[h])key=key*20+(s[l]?s[l]+1:live[l]);
 auto it=cache.find(key);if(it!=cache.end())return it->second;
 Tab tab;A b=s;vector<int> free;int lo=local(h,s);
 for(int l:J[h])if(live[l])free.push_back(l);
 int light[20]={};
 for(int m=0;m<(1<<(int)free.size());m++){
  for(int j=0;j<(int)free.size();j++)b[free[j]]=(m>>j)&1;
  int t=local(h,b);
  if(t<=M)light[t]=max(light[t],bc(m));
 }
 for(int c=lo;c<=M;c++){
  if(c)light[c]=max(light[c],light[c-1]);
  int w=T(c),u=c*c*c-light[c];
  for(int l:J[h])if(s[l]){
   int y=s[l];w-=T(y)+(c-y)*C(y);u-=3*c*y*y-2*y*y*y;
  }
  tab[c]={w,u};
  if(c>lo)assert(w>=tab[c-1].w);
 }
 return cache.emplace(key,tab).first->second;
}
void branch(const A&s,const A&B,A cap){
 nodes++;if(!bounds(s,B,cap))return;
 auto [v,p]=vp(s);
 if(p<0){
  lp++;
  for(int u:{0,1,2,4,8,16,32,64,128})if(!top(s,u)){fail++;return;}
  cout<<"HIT a,V,P "<<a<<" "<<v<<" "<<p<<" heights";
  for(int l:L)if(s[l])cout<<" "<<l<<":"<<s[l];
  for(int h:H)if(s[h])cout<<" "<<h<<":"<<s[h];cout<<endl;exit(42);
 }
 int need=p+1,available=0,budget=a*a*a,score=-1,pick=0;
 A live{};for(int l:L){
  int y=s[l];if(y){budget-=3*a*y*y-2*y*y*y;continue;}
  int k=I[l].size(),gain=-3*a-2*(k-1);
  for(int h:I[l])gain+=3*cap[h];
  live[l]=(gain>0);
 }
 const Tab*tabs[41];int nt=0,low[41],high[41];
 for(int h:H){
  const auto&t=options(h,s,live);int lo=s[h],hi=cap[h],rg=t[hi].w-t[lo].w;
  available+=rg;
  if(rg==0){int mn=t[lo].u;for(int i=lo+1;i<=hi;i++)mn=min(mn,t[i].u);budget-=mn;continue;}
  int rate=rg*100/(1+hi-lo);
  if(rate>score){pick=h;score=rate;}
  tabs[nt]=&t;low[nt]=lo;high[nt++]=hi;
 }
 if(available<need)return;
 vector<int>d(need+1,10000000),e(d);d[0]=0;
 for(int j=0;j<nt;j++){
  const auto&t=*tabs[j];int lo=low[j],hi=high[j];fill(e.begin(),e.end(),10000000);
  for(int i=0;i<=need;i++)if(d[i]<10000000)
   for(int k=lo;k<=hi;k++){int q=min(need,i+t[k].w-t[lo].w);e[q]=min(e[q],d[i]+t[k].u);}
  d.swap(e);
 }
 if(d[need]>=budget)return;
 // A non-nef closure cannot be repaired by increasing heights here:
 // all remaining nonlocal intervals have bottom empty or a point.
 if(nodes%7==0)for(int u:{0,1,2,4,8,16,32,64,128})if(!top(s,u))return;
 assert(pick);const auto&t=options(pick,s,live);
 for(int hi=cap[pick];hi>=s[pick];){
  int lo=hi;while(lo>s[pick]&&t[lo-1].w==t[hi].w)lo--;
  A q=s,c=cap;q[pick]=lo;c[pick]=hi;
  if(close(q,c,&B))branch(q,B,c);
  hi=lo-1;
 }
}
bool canonical(const A&B){
 for(auto&g:G)for(int l:L)if(B[l]!=B[g[l]]){
  if(B[l]<B[g[l]])return false;break;}
 return true;
}
void dfs(const A&s,A&B,const A&cap,int next,int n){
 bool fixed=true;
 for(int i=0;i<(int)L.size();i++)if(s[L[i]]>max(1,B[L[i]])){
  if(i<next)return;fixed=false;
 }
 if(fixed&&n){seeds++;branch(s,B,cap);}
 for(int i=next;i<(int)L.size();i++){
  int l=L[i];
  for(int y=max(2,s[l]);y<=(sub(l,K)?M:min(M,a-M));y++){
   B[l]=y;
   if(canonical(B)){A q=s;q[l]=y;if(close(q,cap,nullptr))dfs(q,B,cap,i+1,n+1);}
   B[l]=0;
  }
  if(s[l]>1&&!B[l])break;
 }
}
int main(int argc,char**argv){
 a=atoi(argv[1]);M=atoi(argv[2]);K=atoi(argv[3]);assert(M<19);
 for(int p=1;p<256;p*=2)pt.push_back(p);
 for(int x:{17,34,68,136})for(int y:{17,34,68,136})if(x<y&&(x|y)!=85)H.push_back(x|y);
 for(int t=1;t<256;t++){
  if(bc(t)==2)L.push_back(t);
  if(bc(t)==3&&none_of(H.begin(),H.end(),[&](int h){return sub(t,h);}))H.push_back(t);
 }
 sort(H.begin(),H.end());
 for(int h:H){for(int l:L)if(sub(l,h)){
  I[l].push_back(h);J[h].push_back(l);if(bc(h)==4&&l<(h^l))dis[h].push_back(l);}
  int i=0;for(int p:pt)if(p&h){for(int l:J[h])if(l&p)star[h][i].push_back(l);i++;}}
 array<int,4> perm{0,1,2,3};
 do{if(perm[0]%2||perm[2]%2)continue;for(int flip=0;flip<16;flip++){
  A g{};for(int s=1;s<256;s++){int i=__builtin_ctz(s);
   g[s]=g[s&(s-1)]|(1<<(perm[i%4]+4*((i/4)^((flip>>(i%4))&1))));}
  if(g[K]==K)G.push_back(g);
 }}while(next_permutation(perm.begin(),perm.end()));
 initcuts();A s{},B{},cap{};s[K]=M;cap.fill(M);assert(close(s,cap,nullptr));
 dfs(s,B,cap,0,0);
 cout<<a<<" "<<M<<" "<<K<<" complete: seeds "<<seeds<<" branches "<<nodes
     <<" rejected "<<fail<<"/"<<lp<<endl;
}
'''
start=monotonic()
with TemporaryDirectory() as td:
    path=Path(td)/"test.cpp"; exe=Path(td)/"test"
    path.write_text(src)
    run([which("g++") or "clang++","-std=c++17","-O3","-march=native",
         str(path),"-o",str(exe)],check=True)
    jobs=[(8,4,21)]+[(10,m,k) for m in (8,7,6,5) for k in (7,11,21,51,170)]
    for a,m,k in jobs:
        rem=266-(monotonic()-start)
        if rem<1:break
        try:r=run([str(exe),str(a),str(m),str(k)],text=True,capture_output=True,timeout=rem)
        except TimeoutExpired:
            print("partial anchor",a,m,k,flush=True)
            break
        print(r.stdout.strip(),"elapsed",round(monotonic()-start,1),flush=True)
        if r.returncode==42:break
        assert r.returncode==0,r.stderr
```
