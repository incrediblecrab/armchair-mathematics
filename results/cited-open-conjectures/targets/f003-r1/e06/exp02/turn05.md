```python
import math
import shutil
import subprocess
import tempfile
from pathlib import Path

# Projective matrices act on column vectors over F4, with w^2=w+1.
# An element (A,e) acts by A followed on the input side by Frobenius^e.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using u=uint32_t;
using ll=int64_t;
using M=array<u,9>;
constexpr int V=1<<18, T=50232960;
int f[4][4]={{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
int iv[4]={0,1,3,2};
u sc[4][V],fr[V],proj[V],lead[V];
M I;
struct Hash {
 size_t operator()(const M& a)const{
  uint64_t k=0x9e3779b97f4a7c15ULL;
  for(u x:a) k=(k^x)*1099511628211ULL;
  return k^(k>>29);
 }
};
M readm(string s){
 M a={}; int i=0,j=0;
 for(char ch:s){if(ch=='/'){i++;j=0;}else{a[j++]|=u(ch-'0')<<(2*i);}}
 assert(i==8 && j==9);return a;
}
string text(const M&a){
 string s;
 for(int i=0;i<9;i++){
  if(i)s+='/';
  for(int j=0;j<9;j++)s+=char('0'+((a[j]>>(2*i))&3));
 }
 return s;
}
M norm(M a){
 assert(a[0]);int z=iv[lead[a[0]]];if(z!=1)for(auto &x:a)x=sc[z][x];return a;
}
inline u act(const M&a,u x){
 u v=0;
 for(int j=0;j<9;j++){v^=sc[x&3][a[j]];x>>=2;}
 return v;
}
inline M prod(const M&a,const M&b){
 M r;for(int j=0;j<9;j++)r[j]=act(a,b[j]);return norm(r);
}
M bar(M a){for(auto &x:a)x=fr[x];return a;}
M inv(M a){
 M b=I;
 for(int i=0;i<9;i++){
  int j=i;while(j<9 && !((a[j]>>(2*i))&3))j++;assert(j<9);
  swap(a[i],a[j]);swap(b[i],b[j]);
  int v=iv[(a[i]>>(2*i))&3];
  a[i]=sc[v][a[i]];b[i]=sc[v][b[i]];
  for(j=0;j<9;j++)if(j!=i){
   int k=(a[j]>>(2*i))&3;
   a[j]^=sc[k][a[i]];b[j]^=sc[k][b[i]];
  }
 }
 assert(a==I);return norm(b);
}
struct Q{M m;int e;};
Q mul(const Q&a,const Q&b){return {prod(a.m,a.e?bar(b.m):b.m),a.e^b.e};}
Q inverse(Q a){return {inv(a.e?bar(a.m):a.m),a.e};}
Q pw(Q a,int k){Q b{I,0};while(k){if(k&1)b=mul(b,a);a=mul(a,a);k/=2;}return b;}
int ord(const Q&a){
 Q b{I,0};for(int k=1;k<=180;k++){b=mul(b,a);if(!b.e && b.m==I)return k;}
 cerr<<"unexpected order >180\n";exit(2);
}
bool composite(int n){for(int k=2;k*k<=n;k++)if(n%k==0)return true;return false;}
u img(const Q&a,u x){return proj[act(a.m,a.e?fr[x]:x)];}
vector<M> gens,tr,ti,tbar,tibar,hs,hi,hbar,hibar;
vector<u> pts;
int loc[V];
u root;
unordered_map<M,int,Hash> hind;
Q outer;
bool haveOuter=false;
mt19937 rng(622);

void chain(){
 vector<char> marked(V);
 vector<vector<u>> orbs;
 for(u x=1;x<V;x++)if(proj[x]==x && !marked[x]){
  vector<u> o{x};marked[x]=1;
  for(size_t j=0;j<o.size();j++)for(auto&g:gens){
   u y=proj[act(g,o[j])];if(!marked[y]){marked[y]=1;o.push_back(y);}
  }
  orbs.push_back(move(o));
 }
 vector<int> lens;for(auto&o:orbs)lens.push_back(o.size());
 sort(lens.begin(),lens.end());assert((lens==vector<int>{20520,23256,43605}));
 for(auto&o:orbs)if(o.size()==20520)root=o[0];
 fill(loc,loc+V,-1);pts={root};loc[root]=0;tr={I};ti={I};
 vector<M> gi;for(auto&g:gens)gi.push_back(inv(g));
 for(size_t j=0;j<pts.size();j++)for(int k=0;k<int(gens.size());k++){
  u y=proj[act(gens[k],pts[j])];if(loc[y]!=-1)continue;
  loc[y]=pts.size();pts.push_back(y);
  tr.push_back(prod(gens[k],tr[j]));ti.push_back(prod(ti[j],gi[k]));
 }
 assert(pts.size()==20520);
 for(auto&m:tr)tbar.push_back(bar(m));for(auto&m:ti)tibar.push_back(bar(m));
 unordered_set<M,Hash> sch;
 for(int j=0;j<int(pts.size());j++)for(auto&g:gens){
  int k=loc[proj[act(g,pts[j])]];assert(k>=0);
  sch.insert(prod(ti[k],prod(g,tr[j])));
 }
 vector<M> hgens;hs={I};hind[I]=0;
 for(auto&h:sch)if(!hind.count(h)){
  hgens.push_back(h);
  for(size_t j=0;j<hs.size();j++)for(auto&g:hgens){
   M m=prod(g,hs[j]);if(hind.emplace(m,hs.size()).second)hs.push_back(m);
   assert(hs.size()<=2448);
  }
 }
 assert(hs.size()*pts.size()==T);
 for(auto&m:hs){hi.push_back(inv(m));hbar.push_back(bar(m));hibar.push_back(bar(hi.back()));}
 cout<<"J3_CHAIN orbit="<<pts.size()<<" stabilizer="<<hs.size()
     <<" schreier="<<sch.size()<<" order="<<T<<endl;
}
int indexT(const M&m){
 int j=loc[proj[act(m,root)]];if(j<0)return -1;
 auto p=hind.find(prod(ti[j],m));if(p==hind.end())return -1;
 return j*int(hs.size())+p->second;
}
void findouter(const M&B){
 // The projective unitary centralizer of the irreducible 19 is cyclic
 // of order 171. Search its nine cosets modulo the given 19.
 vector<M> uk{I};for(int i=1;i<9;i++)uk.push_back(prod(uk.back(),gens[0]));
 Q L{I,0};
 for(int it=0;it<2000;it++){
  M a={};for(auto&m:uk){int k=rng()%4;for(int j=0;j<9;j++)a[j]^=sc[k][m[j]];}
  if(!a[0])continue;
  L=pw({norm(a),0},(V-1)/27);
  if(pw(L,9).m==I && pw(L,3).m!=I)break;
 }
 assert(pw(L,9).m==I && pw(L,3).m!=I);
 for(int k=0;k<9;k++){
  Q s=mul(pw(L,k),{norm(B),1}),si=inverse(s);
  bool ok=true;for(auto&g:gens)if(indexT(mul(mul(s,{g,0}),si).m)<0)ok=false;
  if(!ok)continue;
  assert(pw(s,2).m==I && mul(mul(s,{gens[0],0}),si).m==inv(gens[0]));
  outer=s;haveOuter=true;
  cout<<"OUTER_NORMALIZER matrix="<<text(s.m)<<" exponent=Frobenius"
      <<" square=1 U_image=U^-1 all_generator_images_sifted=yes"<<endl;return;
 }
 cout<<"NO_SEMILINEAR_NORMALIZER_FOUND; inner scan still exhaustive"<<endl;
}
struct Cl{
 Q c;int n,z;vector<int> units;
 unordered_map<M,int,Hash> horb;
 vector<unsigned char> allowed;
};
vector<Cl> cls;
ll mass[2]={},num[2]={};
M hc(const Q&c,int h){return prod(hs[h],prod(c.m,c.e?hibar[h]:hi[h]));}
M pull(const Q&d,int j){return prod(ti[j],prod(d.m,d.e?tbar[j]:tr[j]));}
bool allowed(const Cl&C,const Q&d,int j){
 u x=d.e?fr[pts[j]]:pts[j];
 return C.allowed[proj[act(ti[j],act(d.m,x))]];
}
int transport(const Cl&C,const Q&d,bool first){
 if(C.c.e!=d.e)return 0;
 if(first && C.c.m==d.m)return 1;
 int ans=0;
 for(int j=0;j<int(pts.size());j++)if(allowed(C,d,j)){
  auto p=C.horb.find(pull(d,j));if(p==C.horb.end())continue;
  if(first)return 1;ans+=p->second;
 }
 return ans;
}
int existing(const Q&d,int n){
 for(int i=0;i<int(cls.size());i++)
  if(cls[i].c.e==d.e && cls[i].n==n && transport(cls[i],d,true))return i;
 return -1;
}
int insertclass(const Q&c,bool expand){
 int n=ord(c),e=c.e,old=existing(c,n);if(old>=0)return old;
 Cl C;C.c=c;C.n=n;C.allowed.assign(V,0);
 for(int h=0;h<int(hs.size());h++){
  M m=hc(c,h);C.horb[m]++;C.allowed[img({m,e},root)]=1;
 }
 C.z=transport(C,c,false);assert(C.z>0 && T%C.z==0);
 int id=cls.size(),sz=T/C.z;mass[e]+=sz;num[e]++;
 assert(mass[e]<=T);
 if(composite(n))for(int k=2;k<n;k++)
  if(gcd(n,k)==1 && transport(C,pw(c,k),true))C.units.push_back(k);
 cout<<"CLASS "<<id<<" "<<e<<" "<<n<<" "<<sz<<" "<<C.z<<" units";
 for(int k:C.units)cout<<" "<<k;cout<<endl;
 if(composite(n) && C.units.empty())cout<<"NO_UNIT_REP "<<id<<" "<<text(c.m)<<endl;
 cls.push_back(move(C));
 if(expand){Q p=c;for(int k=2;k<n;k++){p=mul(p,c);insertclass(p,false);}}
 return id;
}
vector<M> central(int i){
 const Cl&C=cls[i];assert(C.n>1);vector<M> Z;
 for(int j=0;j<int(pts.size());j++)if(allowed(C,C.c,j)){
  M want=pull(C.c,j);if(!C.horb.count(want))continue;
  for(int h=0;h<int(hs.size());h++)if(hc(C.c,h)==want)Z.push_back(prod(tr[j],hs[h]));
 }
 assert(int(Z.size())==C.z);return Z;
}
template<class Fun> void elements(int i,Fun fn){
 const Cl&C=cls[i];if(C.n==1){fn(C.c);return;}
 auto Z=central(i);vector<char> seen(pts.size());ll count=0;
 for(int j=0;j<int(pts.size());j++)if(!seen[j]){
  int len=0;for(auto&z:Z){
   int k=loc[proj[act(z,pts[j])]];assert(k>=0);if(!seen[k]){seen[k]=1;len++;}
  }
  assert(len>0 && C.z%len==0);
  // t_j^-1 c t_j, then conjugate by the root stabilizer.
  Q r{pull(C.c,j),C.c.e};
  unordered_set<M,Hash> local;
  for(int h=0;h<int(hs.size());h++){
   M m=prod(hi[h],prod(r.m,r.e?hbar[h]:hs[h]));
   if(len<C.z && !local.insert(m).second)continue;
   fn(Q{m,r.e});count++;
  }
 }
 assert(count==T/C.z);
}
void screen(int i,const vector<vector<int>>&pm){
 const auto&C=cls[i];int e=C.c.e;ll cs=T/C.z;
 Q si=e?inverse(outer):Q{I,0};
 auto idx=[&](const Q&b){
  int k=indexT(e?mul(b,si).m:b.m);assert(k>=0);return k;
 };
 vector<bool> member(T);
 elements(i,[&](Q b){int k=idx(b);assert(!member[k]);member[k]=true;});
 vector<ll>N(cls.size()),fusion(cls.size());set<int>mark;
 for(int z=0;z<int(cls.size());z++)if((e||!cls[z].c.e) &&
     find(pm[z].begin(),pm[z].end(),i)!=pm[z].end())
  for(int d:pm[z])if(cls[d].n!=1)mark.insert(d);
 ll check=0;
 for(int d=0;d<int(cls.size());d++)if(!cls[d].c.e){
  ll dd=T/cls[d].z,hits=0;
  elements(d,[&](Q h){hits+=member[idx(mul(C.c,h))];});
  assert(cs*hits%dd==0);N[d]=cs*hits/dd;check+=dd*N[d];
  cout<<"ND "<<i<<" "<<d<<" "<<N[d]<<" cyclic_mark="<<mark.count(d)<<endl;
 }
 assert(check==cs*cs && N[0]==cs);
 for(auto&z:central(i)){
  Q h{z,0};int a=existing(h,ord(h));assert(a>=0);fusion[a]++;
  if(e){h=mul(h,C.c);a=existing(h,ord(h));assert(a>=0);fusion[a]++;}
 }
 ll K=0;for(int d=1;d<int(cls.size());d++)K+=fusion[d]*N[d];
 cout<<"CENTRALIZER_FUSION "<<i;for(auto f:fusion)cout<<" "<<f;
 cout<<" K="<<K<<endl;
}
int main(){
 for(int j=0;j<9;j++)I[j]=1u<<(2*j);
 for(int x=1;x<V;x++){
  int j=0;while(((x>>(2*j))&3)==0)j++;lead[x]=(x>>(2*j))&3;
  for(j=0;j<9;j++){
   int a=(x>>(2*j))&3;fr[x]|=u(iv[a])<<(2*j);
   for(int k=1;k<4;k++)sc[k][x]|=u(f[k][a])<<(2*j);
  }
  proj[x]=sc[iv[lead[x]]][x];
 }
 gens={norm(readm("000000001/100000003/010000000/001000003/000100003/000010002/000001002/000000100/000000012")),
       norm(readm("120101111/003031000/030033000/033023100/023032000/022003000/002110000/020021001/012002010")),
       norm(readm("221222230/011000230/122003310/230000211/323001021/100332310/131320102/131330100/213112003"))};
 chain();
 findouter(readm("132201033/003113310/031133100/030232021/023223233/021130323/002001221/020012211/013220103"));
 vector<Q> alphabet;for(auto&g:gens){alphabet.push_back({g,0});alphabet.push_back({inv(g),0});}
 if(haveOuter)alphabet.push_back(outer);
 insertclass({I,0},false);
 for(auto&g:alphabet)insertclass(g,true);
 for(int it=0;it<12000 && (mass[0]<T || (haveOuter && mass[1]<T));it++){
  Q c{I,0};int steps=15+rng()%55;
  while(steps--)c=mul(c,alphabet[rng()%alphabet.size()]);
  if(mass[c.e]<T)insertclass(c,true);
  if(it==500 || it==2000)cout<<"PROGRESS "<<it<<" "<<mass[0]<<" "<<mass[1]<<endl;
 }
 cout<<"MASS "<<mass[0]<<" "<<mass[1]<<" CLASS_COUNTS "<<num[0]<<" "<<num[1]<<endl;
 assert(mass[0]==T && (!haveOuter || mass[1]==T));
 if(haveOuter){
  Q g{gens[0],0};int a=existing(g,19),b=existing(inverse(g),19);
  assert(a>=0 && b>=0 && a!=b);
  cout<<"OUTER_CERT separate_T_classes_of_U_and_inverse "<<a<<" "<<b<<endl;
 }
 vector<int> todo;int cnt[2]={};
 for(int i=0;i<int(cls.size());i++)if(composite(cls[i].n)){
  cnt[cls[i].c.e]++;if(cls[i].units.empty())todo.push_back(i);
 }
 cout<<"UNIT_SCREEN composite "<<cnt[0]<<" "<<cnt[1]<<" survivors "<<todo.size()<<endl;
 if(!todo.empty()){
  vector<vector<int>>pm;
  for(auto&C:cls){
   vector<int>p;Q q{I,0};
   for(int k=0;k<C.n;k++){
    int j=existing(q,C.n/gcd(k,C.n));assert(j>=0);p.push_back(j);q=mul(q,C.c);
   }
   pm.push_back(move(p));
  }
  for(int i:todo)screen(i,pm);
 }
 cout<<"COMPLETE"<<endl;
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as td:
    exe = str(Path(td) / "j3scan")
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=src, text=True, check=True)
    try:
        p = subprocess.run([exe], capture_output=True, text=True, timeout=276)
        out = p.stdout
        print(out, end="")
        if p.stderr:
            print(p.stderr[-2000:])
        if p.returncode:
            print("EXIT", p.returncode)
    except subprocess.TimeoutExpired as ex:
        out = ex.stdout or b""
        if isinstance(out, bytes):
            out = out.decode()
        print(out, end="")
        print("TIME_LIMIT")

# Independently test simplicity from the exact inner class census: a normal
# subgroup is a union of classes; its order and quotient order impose element
# order restrictions. No recognition from a random element order spectrum.
T = 50232960
inner = [(int(s[3]), int(s[4])) for line in out.splitlines()
         if (s := line.split()) and s[0] == "CLASS" and s[2] == "0"]
if sum(size for n, size in inner) == T:
    divisors = sorted({q for i in range(1, math.isqrt(T)+1) if T % i == 0
                       for q in (i, T//i)})
    possible = []
    for d in divisors[1:-1]:
        must = sum(size for n, size in inner if math.gcd(n, T//d) == 1)
        if must > d:
            continue
        choices = 1
        for n, size in inner:
            if math.gcd(n, T//d) > 1 and d % n == 0 and size <= d-must:
                choices |= choices << size
        if (choices >> (d-must)) & 1:
            possible.append(d)
    print("PROPER_NONTRIVIAL_NORMAL_ORDERS_NOT_EXCLUDED", possible)
```
