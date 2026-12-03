```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, TimeoutExpired
from shutil import which
from time import monotonic

# Test the whole shell a-max b=3. Anchor b_A=m; the other heights stay
# fixed as m varies, except c_H=m+e_H in the anchor pencil. All e_H<=2
# and sum e_H<=3. Every nonanchor line has b<=2 for a big divisor.
#
# P(m+1)-P(m)=1-sum C2(e_H)-sum_skew C2(b_j), where "skew" means
# no common plane with A. At most one summand can be 1: two skew
# heavy lines cannot meet (their plane would cost >=4), and if disjoint
# they and A require m+4 weights. An e_H=2 also forbids a skew heavy
# line, by the interval starting at its intersection with H.
#
# For m>=15, nefness stabilizes. Reduce m to 15. In [empty,E] remove
# m-15 weight from A, preserving at least min(w_p,3) at each endpoint.
# For [p,E] with p in A, remove from its other endpoint; for p off A,
# remove from the unique pencil plane through p, minus p, preserving
# min(w_q,3) on each of its <=3 elements. Its mass is >=m in that
# interval. Every nonpencil demand is <=3. Local plane stars/matchings
# remain valid, and a skew line pencil demands at most 6*3=18=a(15).
# V is affine in m; a nef class at 15 has V>=0. Hence any hit at
# m>=16 gives a hit at 16 by affine V and nondecreasing P.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using Z=array<int,256>;
vector<int> pt,L,H,J[256],I[256],stars[256][4],P,freeH,rest;
vector<Z> grp;
int A,m,a;
long long seeds=0,nodes=0,check=0,reject=0;
int bc(int x){return __builtin_popcount((unsigned)x);}
bool sub(int x,int y){return (x&y)==x;}
int C2(int x){return x*(x-1)/2;}
int C3(int x){return x*(x-1)*(x-2)/6;}
int loc(int h,const Z&s){
 int v=0;
 for(int i=0;i<bc(h);i++){int n=0;for(int l:stars[h][i])n+=s[l];v=max(v,n);}
 if(bc(h)==4)for(int l:J[h])v=max(v,s[l]+s[h^l]);
 return v;
}
pair<int,int> vp(const Z&s){
 int v=a*a*a,p=C3(a-1);
 for(int h:H){int c=s[h];v-=c*c*c;p-=C3(c);}
 for(int l:L){int b=s[l],k=I[l].size(),d=a+(k-1)*b;
  for(int h:I[l])d-=s[h];
  v+=(k-1)*b*b*b-3*d*b*b;p+=(k-1)*C3(b)+(1-d)*C2(b);
 }
 return {v,p};
}
bool close(Z&s,const Z&B,const Z&cap){
 bool more;
 do{
  more=false;
  for(int h:H){int v=max(s[h],loc(h,s));if(v>cap[h])return false;
   more|=v>s[h];s[h]=v;}
  for(int l:L){int t=-a,k=I[l].size();for(int h:I[l])t+=s[h];
   int v=max(s[l],(max(0,t)+k-2)/(k-1));if(v>max(1,B[l]))return false;
   more|=v>s[l];s[l]=v;}
 }while(more);
 for(int p:pt){int t=0;for(int l:L)if(l&p)t+=s[l];if(t>a)return false;}
 return vp(s).first>0;
}
// Exact optimum of the fractional packing dual, with a fraction-free tableau.
bool top(const Z&s,int u){
 vector<int> ps,f;for(int p:pt)if(p!=u)ps.push_back(p);
 for(int l:L)if(s[l]&&sub(u,l))f.push_back(l);
 for(int h:H)if(s[h]&&sub(u,h))f.push_back(h);
 int r=ps.size(),n=f.size()+r;
 long long d[9][80]={};int bas[8];
 for(int i=0;i<r;i++){for(int j=0;j<(int)f.size();j++)d[i][j]=(ps[i]&f[j])!=0;
  bas[i]=f.size()+i;d[i][bas[i]]=d[i][n]=1;}
 for(int j=0;j<(int)f.size();j++)d[r][j]=-s[f[j]];
 long long den=1;
 while(true){
  if(d[r][n]>den*a)return false;
  int j=0;while(j<n&&d[r][j]>=0)j++;if(j==n)return true;
  int b=-1;
  for(int i=0;i<r;i++)if(d[i][j]>0&&(b<0||
   d[i][n]*d[b][j]<d[b][n]*d[i][j]||
   (d[i][n]*d[b][j]==d[b][n]*d[i][j]&&bas[i]<bas[b])))b=i;
  assert(b>=0);long long pivot=d[b][j];
  for(int i=0;i<=r;i++)if(i!=b){
   long long x=d[i][j];
   for(int k=0;k<=n;k++){long long t=pivot*d[i][k]-x*d[b][k];
    assert(t%den==0);d[i][k]=t/den;}
  }
  den=pivot;bas[b]=j;
 }
}
bool support(int s,int u,const Z&h){
 if(!s)return false;
 for(int k:P)if(h[k]>m && !(s&k))return false;
 if(u){for(int q:pt)if(!(A&q)&&h[u|q]&&!(s&q))return false;}
 else for(int l:L)if(!(l&A)&&h[l]&&!(s&l))return false;
 return true;
}
void branch(const Z&s,const Z&B,Z cap,int first){
 nodes++;auto [v,p]=vp(s);
 if(p<0){
  check++;for(int u:{0,1,2,4,8,16,32,64,128})if(!top(s,u)){reject++;return;}
  cout<<"HIT a,V,P "<<a<<" "<<v<<" "<<p<<" heights";
  for(int l:L)if(s[l])cout<<" "<<l<<":"<<s[l];
  for(int h:H)if(s[h])cout<<" "<<h<<":"<<s[h];cout<<endl;exit(42);
 }
 // Any height-three plane off the pencil exhausts the outside budget
 // on [H intersect A,E]. All tall planes of the same category must
 // contain the support of the same three outside units.
 int tot=0;vector<int> active;
 for(int u:{0,A&-A,A^(A&-A)}){
  int allowed=255^A;
  for(int h:rest)if((h&A)==u&&s[h]==3)allowed&=h;
  if(!support(allowed,u,s))return;
  vector<int> pool;
  for(int i=first;i<(int)freeH.size();i++){int h=freeH[i];
   if((h&A)!=u||s[h]==3||cap[h]<3)continue;
   if(support(allowed&h,u,s)){pool.push_back(h);active.push_back(i);}
  }
  int mx=0;
  for(int z=allowed;z;z=(z-1)&allowed)if(support(z,u,s)){
   int n=0;for(int h:pool)n+=sub(z,h);mx=max(mx,n);
  }
  tot+=mx;
 }
 if(tot<=p)return;
 sort(active.begin(),active.end());
 for(int i:active){
  int h=freeH[i];Z t=s;t[h]=3;
  if(close(t,B,cap))branch(t,B,cap,i+1);
  cap[h]=2;
 }
}
void decorate(const Z&base,const Z&cap,const vector<int>&choices,int i,Z&B){
 if(i<(int)choices.size()){
  decorate(base,cap,choices,i+1,B);
  B[choices[i]]=2;decorate(base,cap,choices,i+1,B);B[choices[i]]=0;return;
 }
 Z s=base;for(int l:L)s[l]=B[l];
 for(auto&g:grp){
  bool smaller=false;
  for(int h:P)if(s[h]!=s[g[h]]){smaller=s[h]<s[g[h]];goto compared;}
  for(int l:L)if(B[l]!=B[g[l]]){smaller=B[l]<B[g[l]];break;}
  compared:if(smaller)return;
 }
 if(!close(s,B,cap))return;
 seeds++;freeH.clear();
 for(int h:rest){
  bool f=true;for(int l:J[h])if(B[l]>=2)f=false;
  if(f)freeH.push_back(h);
 }
 // Branch only on free tall planes. On a nonfree off-pencil plane,
 // exactly one heavy line is incident, and its Euler marginal cancels
 // C3(3)-C3(2). Raising a light line never changes P.
 branch(s,B,cap,0);
}
void extras(int i,int rem,Z&s,Z&cap){
 if(i<(int)P.size()){
  int h=P[i];
  for(int e=0;e<=min(2,rem);e++){s[h]=cap[h]=m+e;extras(i+1,rem-e,s,cap);}
  return;
 }
 Z B{};B[A]=m;vector<int> cop,skew;
 bool two=false;for(int h:P)two|=s[h]==m+2;
 for(int l:L)if(l!=A){
  int h0=0;for(int h:P)if(sub(l,h))h0=h;
  if(h0&&s[h0]==m+2)cop.push_back(l);
  if(!h0&&!two)skew.push_back(l);
 }
 decorate(s,cap,cop,0,B);
 for(int j:skew){B[j]=2;decorate(s,cap,{},0,B);B[j]=0;}
}
int main(int argc,char**argv){
 A=atoi(argv[1]);m=atoi(argv[2]);a=m+3;
 for(int p=1;p<256;p*=2)pt.push_back(p);
 for(int x:{17,34,68,136})for(int y:{17,34,68,136})if(x<y&&(x|y)!=85)H.push_back(x|y);
 for(int x=1;x<256;x++){
  if(bc(x)==2)L.push_back(x);
  if(bc(x)==3&&none_of(H.begin(),H.end(),[&](int h){return sub(x,h);}))H.push_back(x);
 }
 sort(H.begin(),H.end());
 for(int h:H){
  for(int l:L)if(sub(l,h)){J[h].push_back(l);I[l].push_back(h);}
  int n=0;for(int p:pt)if(p&h){for(int l:J[h])if(l&p)stars[h][n].push_back(l);n++;}
  if(sub(A,h))P.push_back(h);else rest.push_back(h);
 }
 array<int,4> perm{0,1,2,3};
 do{if(perm[0]%2||perm[2]%2)continue;for(int fl=0;fl<16;fl++){
  Z g{};for(int s=1;s<256;s++){int i=__builtin_ctz(s);
   g[s]=g[s&(s-1)]|(1<<(perm[i%4]+4*((i/4)^((fl>>(i%4))&1))));}
  if(g[A]==A)grp.push_back(g);
 }}while(next_permutation(perm.begin(),perm.end()));
 Z s{},cap{};cap.fill(3);extras(0,3,s,cap);
 cout<<m<<" "<<A<<" seeds "<<seeds<<" nodes "<<nodes<<" exact rejected "<<reject<<"/"<<check<<endl;
}
'''
start=monotonic()
with TemporaryDirectory() as td:
    path=Path(td)/"test.cpp"; exe=Path(td)/"test"
    path.write_text(cpp)
    run([which("g++") or "clang++","-std=c++17","-O3",str(path),"-o",str(exe)],check=True)
    for m in [16,*range(7,16)]:
        for anchor in (3,5,17,10,34):
            rem=265-(monotonic()-start)
            if rem<=1:break
            try:r=run([str(exe),str(anchor),str(m)],text=True,capture_output=True,timeout=rem)
            except TimeoutExpired:
                print("partial shell m,anchor",m,anchor,flush=True)
                break
            print(r.stdout.strip(),flush=True)
            if r.returncode==42:raise SystemExit
            assert r.returncode==0,r.stderr
        else:continue
        break
```
