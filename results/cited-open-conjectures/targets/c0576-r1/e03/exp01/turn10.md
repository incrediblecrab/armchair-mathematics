```python
from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import run, TimeoutExpired
from shutil import which
from time import monotonic

# Enumerate heavy supports, then branch on the exact Euler debit of
# each plane. Planes with equal debit need only one interval branch:
# impose its lower endpoint, propagate, and keep the upper endpoint as
# a cap. Light-line heights are implicit in the least closure.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using A=array<int,256>;
vector<int> pts,L,H,F,J[256],I[256],st[256][4],disj[256];
vector<A> group;
int a,M,K;
long long supports=0,branches=0,nearhit=0,rejected=0;
int bc(int s){return __builtin_popcount((unsigned)s);}
bool sub(int x,int y){return (x&y)==x;}
int C(int x){return x*(x-1)/2;}
int T(int x){return x*(x-1)*(x-2)/6;}
int local(int h,const A&s){
 int v=0;
 for(int i=0;i<bc(h);i++){int n=0;for(int l:st[h][i])n+=s[l];v=max(v,n);}
 for(int l:disj[h])v=max(v,s[l]+s[h^l]);
 return v;
}
pair<int,int> vp(const A&s){
 int v=a*a*a,p=T(a-1);
 for(int h:H){int c=s[h];v-=c*c*c;p-=T(c);}
 for(int l:L){int b=s[l],k=I[l].size(),d=a+(k-1)*b;
  for(int h:I[l])d-=s[h];
  v+=(k-1)*b*b*b-3*d*b*b;p+=(k-1)*T(b)+(1-d)*C(b);
 }
 return {v,p};
}
bool close(A&s,const A&cap,const A*B){
 bool again;
 do{
  again=false;
  for(int h:H){
   int v=max(s[h],local(h,s));if(v>cap[h])return false;
   again|=v>s[h];s[h]=v;
  }
  for(int l:L){
   int d=-a,k=I[l].size();for(int h:I[l])d+=s[h];
   int v=max(s[l],(max(0,d)+k-2)/(k-1));
   if(v>M || (!sub(l,K)&&v>a-M) || (B&&v>max(1,(*B)[l])))return false;
   again|=v>s[l];s[l]=v;
  }
 }while(again);
 int b1=0,b2=0;
 for(int l:L){int t=s[l];if(t>b1){b2=b1;b1=t;}else b2=max(b2,t);}
 if(b1+b2>=a)return false;
 for(int p:pts){int v=0;for(int l:L)if(l&p)v+=s[l];if(v>a)return false;}
 return vp(s).first>0;
}
// Maximum fractional packing dual of [u,E]. All tableau entries are
// integers scaled by the determinant of the current basis (Bland pivots).
bool rational_top(const A&s,int u){
 vector<int> ps;for(int p:pts)if(p!=u)ps.push_back(p);
 vector<int> f;for(int t:F)if(sub(u,t)&&s[t])f.push_back(t);
 int m=ps.size(),n=f.size()+m;
 vector<vector<long long>> d(m+1,vector<long long>(n+1));vector<int> basis(m);
 for(int i=0;i<m;i++){
  for(int j=0;j<(int)f.size();j++)d[i][j]=(ps[i]&f[j])!=0;
  basis[i]=f.size()+i;d[i][basis[i]]=d[i][n]=1;
 }
 for(int j=0;j<(int)f.size();j++)d[m][j]=-s[f[j]];
 long long den=1;
 while(true){
  if(d[m][n]>a*den)return false;
  int e=0;while(e<n&&d[m][e]>=0)e++;if(e==n)return true;
  int r=-1;
  for(int i=0;i<m;i++)if(d[i][e]>0){
   if(r==-1 || d[i][n]*d[r][e]<d[r][n]*d[i][e] ||
      (d[i][n]*d[r][e]==d[r][n]*d[i][e]&&basis[i]<basis[r]))r=i;
  }
  assert(r>=0);
  long long p=d[r][e];for(int i=0;i<=m;i++)if(i!=r){
   long long x=d[i][e];
   for(int j=0;j<=n;j++){
    long long v=p*d[i][j]-x*d[r][j];assert(v%den==0);d[i][j]=v/den;
   }
  }
  den=p;basis[r]=e;
 }
}
bool caps(const A&s,const A&B,A&cap){
 for(int u:{0,1,2,4,8,16,32,64,128}){
  A dp{},base{};int rem=a;
  if(u)for(int p:pts)if(p!=u)rem-=s[p|u];
  for(int t:F)if(sub(u,t)){
   if(u)for(int l:J[t])if(u&l)base[t]+=s[l];
   if(u && bc(t)==2)base[t]=s[t];
   int v=s[t]-base[t];if(v<=0)continue;
   int x=t^u,f=255^t;
   for(int z=f;;z=(z-1)&f){dp[z|x]=max(dp[z|x],dp[z]+v);if(!z)break;}
  }
  if(dp[255^u]>rem)return false;
  for(int h:H)if(sub(u,h))cap[h]=min(cap[h],base[h]+rem-dp[255^h]);
 }
 for(int l:L){
  int rem=a+((int)I[l].size()-1)*max(B[l],1);
  for(int h:I[l])rem-=s[h];
  for(int h:I[l])cap[h]=min(cap[h],s[h]+rem);
 }
 for(int h:H){
  for(int j:H)if(j!=h&&bc(h&j)==2)
   cap[h]=min(cap[h],a+max(B[h&j],1)-s[j]);
  if(cap[h]<s[h])return false;
 }
 return true;
}
using Opt=pair<int,int>;
map<vector<int>,vector<Opt>> memo;
vector<Opt> options(int h,const A&s,const A&B,int cap){
 vector<int> key{bc(h),s[h],cap};
 for(int l:J[h])key.push_back(s[l]);
 auto it=memo.find(key);if(it!=memo.end())return it->second;
 A tmp=s;vector<int> free;for(int l:J[h])if(!s[l])free.push_back(l);
 vector<int> most(cap+1,-999);
 for(int m=0;m<(1<<(int)free.size());m++){
  for(int i=0;i<(int)free.size();i++)tmp[free[i]]=(m>>i)&1;
  int n=0;for(int l:J[h])n+=tmp[l]==1;
  for(int c=max(s[h],local(h,tmp));c<=cap;c++)most[c]=max(most[c],n);
 }
 vector<Opt> opts;
 for(int c=s[h];c<=cap;c++){
  assert(most[c]>=0);
  int w=T(c),u=c*c*c-most[c];
  for(int l:J[h])if(B[l]){
   int b=B[l];w-=T(b)+(c-b)*C(b);u-=3*c*b*b-2*b*b*b;
  }
  if(!opts.empty())assert(w>=opts.back().first);
  opts.push_back({w,u});
 }
 return memo[key]=opts;
}
void branch(const A&s,const A&B,A cap){
 branches++;
 if(!caps(s,B,cap))return;
 auto [v,p]=vp(s);
 if(p<0){
  nearhit++;
  for(int u:{0,1,2,4,8,16,32,64,128})if(!rational_top(s,u)){rejected++;return;}
  cout<<"EXACT HIT a,V,P "<<a<<" "<<v<<" "<<p<<" heights";
  for(int f:F)if(s[f])cout<<" "<<f<<":"<<s[f];cout<<endl;exit(42);
 }
 // Relative to W at the closure, collect at least p+1 extra Euler
 // debit with minimum volume cost; this relaxes inter-plane coupling.
 int need=p+1,avail=0,budget=a*a*a;
 for(int l:L){int b=B[l];if(b)budget-=3*a*b*b-2*b*b*b;else if(s[l])budget--;}
 vector<vector<Opt>> all;
 int pick=-1,score=-1;vector<int> starts;
 for(int h:H){
  auto t=options(h,s,B,cap[h]);int w0=t[0].first;
  int range=t.back().first-w0;avail+=range;
  int candidate=range*100/(1+cap[h]-s[h]);
  if(range>0&&candidate>score){
   score=candidate;pick=h;starts={s[h]};
   for(int i=1;i<(int)t.size();i++)if(t[i].first!=t[i-1].first)starts.push_back(s[h]+i);
  }
  vector<Opt> opt;
  for(auto [w,u]:t){
   if(opt.empty()||opt.back().first!=w-w0)opt.push_back({w-w0,u});
   else opt.back().second=min(opt.back().second,u);
  }
  if(opt.size()==1)budget-=opt[0].second;else all.push_back(opt);
 }
 if(avail<need)return;
 vector<int>d(need+1,10000000);d[0]=0;
 for(auto &t:all){
  vector<int> e(need+1,10000000);
  for(int i=0;i<=need;i++)if(d[i]<10000000)
   for(auto [w,u]:t)e[min(need,i+w)]=min(e[min(need,i+w)],d[i]+u);
  d.swap(e);
 }
 if(budget<=d[need])return;
 assert(pick>=0);
 for(int i=(int)starts.size()-1;i>=0;i--){
  A t=s,c=cap;t[pick]=starts[i];
  if(i+1<(int)starts.size())c[pick]=starts[i+1]-1;
  if(close(t,c,&B))branch(t,B,c);
 }
}
void dfs(const A&s,A&B,const A&cap,int next,int n){
 bool fixed=true;
 for(int i=0;i<(int)L.size();i++)if(s[L[i]]>max(1,B[L[i]])){
  if(i<next)return;fixed=false;
 }
 if(n&&fixed){
  bool canon=true;
  for(auto &g:group){for(int l:L)if(B[l]!=B[g[l]]){
   if(B[l]<B[g[l]])canon=false;break;
  }if(!canon)break;}
  if(canon){supports++;branch(s,B,cap);}
 }
 for(int i=next;i<(int)L.size();i++){
  int l=L[i];
  for(int b=max(2,s[l]);b<=(sub(l,K)?M:min(M,a-M));b++){
   A t=s;t[l]=b;if(!close(t,cap,nullptr))continue;
   B[l]=b;dfs(t,B,cap,i+1,n+1);B[l]=0;
  }
  if(s[l]>1&&!B[l])break;
 }
}
int main(int argc,char**argv){
 a=atoi(argv[1]);M=atoi(argv[2]);K=atoi(argv[3]);
 for(int p=1;p<256;p*=2)pts.push_back(p);
 for(int x:{17,34,68,136})for(int y:{17,34,68,136})
  if(x<y&&(x|y)!=85)H.push_back(x|y);
 for(int x=1;x<256;x++){
  if(bc(x)==2)L.push_back(x);
  if(bc(x)==3&&none_of(H.begin(),H.end(),[&](int h){return sub(x,h);}))H.push_back(x);
 }
 sort(H.begin(),H.end());assert(H.size()==41);
 for(int h:H){
  for(int l:L)if(sub(l,h)){
   J[h].push_back(l);I[l].push_back(h);
   if(bc(h)==4&&l<(h^l))disj[h].push_back(l);
  }
  int i=0;for(int p:pts)if(p&h){for(int l:J[h])if(p&l)st[h][i].push_back(l);i++;}
 }
 F=L;F.insert(F.end(),H.begin(),H.end());
 array<int,4> perm{0,1,2,3};
 do{if((perm[0]%2)||(perm[2]%2))continue;for(int f=0;f<16;f++){
  A g{};for(int s=1;s<256;s++){int i=__builtin_ctz(s);
   g[s]=g[s&(s-1)]|(1<<(perm[i%4]+4*((i/4)^((f>>(i%4))&1))));
  }
  if(g[K]==K)group.push_back(g);
 }}while(next_permutation(perm.begin(),perm.end()));
 A s{},B{},cap{};s[K]=M;cap.fill(M);assert(close(s,cap,nullptr));
 dfs(s,B,cap,0,0);
 cout<<a<<" "<<M<<" "<<K<<" complete: supports "<<supports<<" nodes "<<branches
     <<" negative big closures "<<nearhit<<" exact LP rejected "<<rejected<<endl;
}
'''
start=monotonic()
with TemporaryDirectory() as td:
    path=Path(td)/"test.cpp"; exe=Path(td)/"test"
    path.write_text(src)
    run([which("g++") or "clang++","-std=c++17","-O3",str(path),"-o",str(exe)],check=True)
    for a in range(6,13):
        for m in range(2,a-1):
            for k in (7,11,21,51,170):
                rem=270-(monotonic()-start)
                if rem<1:break
                try:r=run([str(exe),str(a),str(m),str(k)],text=True,capture_output=True,timeout=rem)
                except TimeoutExpired:
                    print("partial anchor",a,m,k,flush=True)
                    break
                print(r.stdout.strip(),flush=True)
                if r.returncode==42:raise SystemExit
                assert r.returncode==0,r.stderr
            else:continue
            break
        else:continue
        break
```
