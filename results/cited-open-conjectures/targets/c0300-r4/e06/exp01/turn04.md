```python
import base64
import shutil
import subprocess
import tempfile
import zlib
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using B=uint64_t; using U=uint32_t; using T=array<array<unsigned char,3>,24>;
using P=array<int,14>;
int pc(B x){return __builtin_popcountll(x);}
int lo(B x){return __builtin_ctzll(x);}
void ck(bool b){if(!b)throw runtime_error("invariant");}
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
struct Map{
 int n,deg[14]{},nb[14][14]{},r[2][14][14]{},f[14][14]{};
 Map(int N,const T&t):n(N){
  for(int i=0;i<2*n-4;i++)for(int j=0;j<3;j++){
   int a=t[i][j],b=t[i][(j+1)%3],c=t[i][(j+2)%3];
   nb[a][deg[a]++]=b;r[0][a][b]=c;r[1][a][c]=b;f[a][b]=i;
  }
 }
 string key(vector<P>*labels=nullptr)const{
  int low=1000000,k=0;array<array<int,3>,144> flags;
  for(int a=0;a<n;a++)for(int j=0;j<deg[a];j++)for(int s=0;s<2;s++){
   int b=nb[a][j],z=((deg[a]*16+deg[b])*16+deg[r[s][a][b]])*16+deg[r[1-s][a][b]];
   if(z<low){low=z;k=0;}if(z==low)flags[k++]={a,b,s};
  }
  string best;
  for(int l=0;l<k;l++){
   auto [a,b,s]=flags[l];P id{};id.fill(-1);int q[14],p[14],tail=1,z=0;char buf[90];
   q[0]=a;p[0]=b;id[a]=0;
   for(int i=0;i<tail;i++){int u=q[i],v=p[i];do{
    if(id[v]<0){q[tail]=v;p[tail]=u;id[v]=tail++;}
    buf[z++]=id[v];v=r[s][u][v];
   }while(v!=p[i]);buf[z++]=15;}
   ck(tail==n&&z==7*n-12);string t(buf,z);
   if(best.empty()||t<best){best=t;if(labels)labels->clear();}
   if(labels&&best==t)labels->push_back(id);
  }return best;
 }
};
vector<vector<T>> levels(int end){
 int known[]={0,0,0,0,1,1,2,5,14,50,233,1249,7595,49566,339722};
 vector<vector<T>> L(end+1);T t{};t[0]={0,1,2};t[1]={0,3,1};t[2]={0,2,3};t[3]={1,3,2};
 L[4].push_back(t);
 for(int n=4;n<end;n++){
  unordered_set<string> seen;seen.reserve(known[n+1]*5/4);
  for(auto &a:L[n]){Map m(n,a);
   for(int v=0;v<n;v++)for(int j=0;j<m.deg[v];j++){
    int k[4]={m.nb[v][j]};for(int i=1;i<4;i++)k[i]=m.r[0][v][k[i-1]];
    for(int l=2;l<=4&&l<=m.deg[v];l++){
     int b=k[0],e=k[l-1];bool ok=true;
     for(int i=0;i<n;i++)if(m.deg[i]+(i==v)*(3-l)+(i==b)+(i==e)<l+1){ok=false;break;}
     if(!ok)continue;T c=a;
     for(int h=0;h<l-1;h++)for(auto &u:c[m.f[v][k[h]]])if(u==v)u=n;
     c[2*n-4]={(unsigned char)v,(unsigned char)b,(unsigned char)n};
     c[2*n-3]={(unsigned char)v,(unsigned char)n,(unsigned char)e};
     if(seen.insert(Map(n+1,c).key()).second)L[n+1].push_back(c);
    }
   }
  }ck(int(L[n+1].size())==known[n+1]);
 }return L;
}
U N[25],bit(int i){return 1u<<i;}
'''
# Keep the adjacency array and bit helper as separate C++ declarations.
src = src.replace("U N[25],bit(int i)", "U N[25]; U bit(int i)")
src += r'''
string g6(){
 string s="X";int z=0,k=0;for(int j=1;j<25;j++)for(int i=0;i<j;i++){
  z=2*z+bool(N[i]&bit(j));if(++k==6){s+=char(z+63);z=k=0;}
 }return s;
}
int u,v,h,colors[24],palette[56],ix[256],fuel;
B compat[56][4];int rel[24][24];
struct Groups{int n=0,a[8]{};};
Groups refine(Groups g,int m){int n=g.n;for(int j=0;j<n;j++)
 if((g.a[j]&m)&&(g.a[j]&~m)){g.a[g.n++]=g.a[j]&~m;g.a[j]&=m;}return g;}
bool search(U left,B *dom,Groups g){
 if(!left)return true;if(--fuel<0)return false;int a=-1,minsz=57;
 for(U l=left;l;l&=l-1){int i=lo(l),k=pc(dom[i]);if(k<minsz){minsz=k;a=i;if(k==1)break;}}
 left^=bit(a);
 for(B opts=dom[a];opts&&fuel>=0;opts&=opts-1){
  int z=lo(opts),m=palette[z];bool ok=true;
  for(int j=0;j<g.n;j++){int miss=g.a[j]&~m;if(miss&&(g.a[j]&m)>(miss&-miss)){ok=false;break;}}
  if(!ok)continue;B nd[24];copy(dom,dom+24,nd);
  for(U l=left;l;l&=l-1){int i=lo(l);if(!(nd[i]&=compat[z][rel[a][i]])){ok=false;break;}}
  if(ok){colors[a]=m;if(search(left,nd,refine(g,m)))return true;}
 }return false;
}
using Dist=vector<pair<U,long long>>;
bool integral(Dist &out){
 B dom[24];fill(dom,dom+24,(B(1)<<56)-1);int a=7,b=h==3?7:11;
 dom[u]=B(1)<<ix[a];dom[v]=B(1)<<ix[b];Groups g;g.a[0]=255;g.n=1;
 fuel=500;
 if(!search(bit(24)-1,dom,refine(refine(g,a),b)))return false;
 for(int j=0;j<8;j++){U mask=0;for(int i=0;i<24;i++)if(colors[i]>>j&1)mask|=bit(i);
 out.push_back({mask,1});}return true;
}
vector<U> cols;
void maximal(U p,U x,U s){
 if(!p){if(!x)cols.push_back(s);return;}
 int best=26;U choice=p;
 for(U l=p|x;l;l&=l-1){int a=lo(l);U c=p&(N[a]|bit(a));int k=pc(c);
  if(k<best){best=k;choice=c;if(!k)return;if(k==1)break;}}
 for(U l=choice;l;l&=l-1){int a=lo(l);U keep=~(N[a]|bit(a));
  maximal(p&keep,x&keep,s|bit(a));p^=bit(a);x|=bit(a);}
}
struct Col{U mask;int s,cost;};
long long denof(const double *x,int n){
 for(int d=1;d<=12000;d++){bool ok=true;for(int j=0;j<n;j++)
  if(abs(x[j]*d-round(x[j]*d))>2e-6){ok=false;break;}if(ok)return d;}
 return 0;
}
long long check(const Dist &w,long long d){
 long long tot=0,c[24]{},joint=0;
 for(auto [m,k]:w){ck(k>=0&&m<bit(24));tot+=k;if((m&bit(u))&&(m&bit(v)))joint+=k;
  for(U l=m;l;l&=l-1){int a=lo(l);ck(!(N[a]&m));c[a]+=k;}}
 ck(tot<=8*d&&*min_element(c,c+24)>=3*d);return min(joint,3*d);
}
// Work in eight units. Nonterminal excess is removable. Put all joint atoms
// first, add unused mass at the empty set, and retain only the first three
// units of each vertex. This preserves min(3, joint) exactly.
bool lp(Dist &w,long long &den,long long &num){
 cols.clear();maximal(bit(24)-1,0,0);int K=cols.size();U uv=bit(u)|bit(v);
 vector<Col>A;for(U s:cols)A.push_back({s|bit(24),1,-int((s&uv)==uv)});
 for(int i=0;i<24;i++)A.push_back({bit(i),-1,0});
 A.push_back({bit(24),1,0});
 for(int i=0;i<24;i++)A.push_back({bit(i),1,256});
 int base[25];double R[25][25]{},b[25];
 for(int i=0;i<25;i++){base[i]=i==24?K+24:K+25+i;R[i][i]=1;b[i]=i==24?8:3;}
 for(int it=0;it<600;it++){
  double y[25]{},value=0,art=0;
  for(int i=0;i<25;i++){int c=A[base[i]].cost;
   if(c)for(int j=0;j<25;j++)y[j]+=c*R[i][j];
   if(c<0)value+=b[i];if(c>0)art+=b[i];}
  auto solution=[&](){
   long long d=denof(b,25);if(!d)return false;Dist a;
   for(int i=0;i<25;i++)if(base[i]<K&&llround(b[i]*d))
    a.push_back({cols[base[i]],llround(b[i]*d)});
   auto j=check(a,d);w=move(a);den=d;num=j;return true;
  };
  if(art<1e-8&&value>=h-1e-8&&solution()&&num>=h*den)return true;
  double tab[4][64];for(int j=0;j<4;j++){tab[j][0]=0;
   for(int k=1;k<64;k++)tab[j][k]=tab[j][k&(k-1)]+y[6*j+lo(k)];}
  int enter=-1;double high=1e-8;bool bland=it>=140;
  for(int j=0;j<K+25;j++){double p;
   if(j<K){U m=cols[j];p=y[24]-A[j].cost+tab[0][m&63]+tab[1][(m>>6)&63]
                  +tab[2][(m>>12)&63]+tab[3][m>>18];}
   else p=j==K+24?y[24]:-y[j-K];
   if(p>high){enter=j;high=p;if(bland)break;}
  }
  if(enter<0){
   if(art>1e-8||!solution())return false;
   if(num>=h*den)return true;
   long long d=denof(y,25);if(!d)return false;
   long long t[25];for(int i=0;i<25;i++)t[i]=llround(d*y[i]);
   ck(t[24]<=0&&*min_element(t,t+24)>=0);
   for(auto m:cols){long long z=t[24]+d*int((m&uv)==uv);
    for(U l=m;l;l&=l-1)z+=t[lo(l)];ck(z<=0);}
   ck(num*d==-den*(3*accumulate(t,t+24,0LL)+8*t[24]));
   return true;
  }
  int row=-1;double col[25],ratio=1e99;
  for(int i=0;i<25;i++){double z=0;for(U l=A[enter].mask;l;l&=l-1)z+=R[i][lo(l)];
   z*=A[enter].s;col[i]=z;if(z<=1e-9)continue;double t=b[i]/z;
   if(t<ratio-1e-9||(abs(t-ratio)<=1e-9&&(row<0||base[i]<base[row]))){ratio=t;row=i;}}
  if(row<0)return false;
  double scale=1/col[row];for(auto &x:R[row])x*=scale;b[row]*=scale;
  for(int i=0;i<25;i++)if(i!=row&&abs(col[i])>1e-12){
   for(int j=0;j<25;j++)R[i][j]-=col[i]*R[row][j];b[i]-=col[i]*b[row];
   if(abs(b[i])<1e-10)b[i]=0;}
  base[row]=enter;
 }return false;
}
map<pair<long long,long long>,long long> hist;
int done,unresolved,strict,by8;uint64_t hashval;
void mix(B z){hashval=(hashval^z)*1099511628211ULL;}
void test(){
 u=lo(N[24]);v=lo(N[24]^bit(u));h=3;U all=bit(24)-1;
 for(int i=0;i<24;i++){U one=N[i]&all,two=0,three=0;
  for(U l=one;l;l&=l-1)two|=N[lo(l)]&all;
  for(U l=two;l;l&=l-1)three|=N[lo(l)]&all;
  for(int j=0;j<24;j++)rel[i][j]=one&bit(j)?1:two&bit(j)?2:three&bit(j)?3:0;
 }
 // Distance two can coexist with a three-edge walk; check the upper bound
 // independently of the exclusive distance classes used for CSP pruning.
 for(U l=N[u]&all;l;l&=l-1)if(N[lo(l)]&N[v]&all)h=2;
 Dist w;long long d=1,j=h;
 if(integral(w))by8++;else if(!lp(w,d,j)){
  if(++unresolved<=5)cout<<"UNRESOLVED "<<g6()<<endl;return;
 }
 ck(check(w,d)==j);if(j<d){
  ++strict;cout<<"NEEDS INDEPENDENT SEPARATOR "<<g6()<<" "<<j<<"/"<<8*d<<endl;
 }
 auto g=gcd(j,8*d);auto f=make_pair(j/g,8*d/g);
 if(!hist[f]++){cout<<"example "<<f.first<<"/"<<f.second<<" "<<g6()
  <<" terminals "<<u<<" "<<v<<" total "<<8*d<<" atoms";
  for(auto [m,k]:w)cout<<" "<<hex<<m<<dec<<":"<<k;cout<<endl;}
 for(auto [m,k]:w){mix(m);mix(k);}mix(d);mix(j);done++;
}
struct Gen{
 Map m;int n,k,ne=0,edge[14][14]{},a[36],b[36],tri=0,hit[36];
 B share[36]{},bad[36]{};vector<array<int,36>> autos;
 Gen(int n,const T&t):m(n,t),n(n),k(29-2*n){
  for(int i=0;i<n;i++){if(m.deg[i]==3)tri|=bit(i);
   for(int j=0;j<m.deg[i];j++){int v=m.nb[i][j];if(v>i){
    edge[i][v]=edge[v][i]=ne;a[ne]=i;b[ne++]=v;}}}
 }
 void run(){
  if(pc(tri)>2*k || 2*k>2*n+pc(tri))return;
  vector<P>labs;m.key(&labs);P inv{};
  for(int i=0;i<n;i++)inv[labs[0][i]]=i;
  for(size_t q=1;q<labs.size();q++){array<int,36> p{};
   for(int i=0;i<ne;i++)p[i]=edge[inv[labs[q][a[i]]]][inv[labs[q][b[i]]]];autos.push_back(p);}
  for(int i=0;i<ne;i++){hit[i]=tri&(bit(a[i])|bit(b[i]));
   for(int c:{a[i],b[i]}){int other=c^a[i]^b[i];
    for(int j=0;j<m.deg[c];j++){int v=m.nb[c][j],e=edge[c][v];share[i]|=B(1)<<e;
     if(v!=other&&v!=m.r[0][c][other]&&v!=m.r[1][c][other])bad[i]|=B(1)<<e;}}}
  B all=(B(1)<<ne)-1;rec(0,0,all,all,tri,k);
 }
 void rec(B s,B d,B ps,B pd,int need,int rem){
  if(!rem){if(need)return;
   for(auto &p:autos){B t=0,z=0;for(B l=s;l;l&=l-1)t|=B(1)<<p[lo(l)];
    if(t<s)return;if(t==s){for(B l=d;l;l&=l-1)z|=B(1)<<p[lo(l)];if(z<d)return;}}
   fill(N,N+25,0);int next=2*n-4,x=-1;
   auto join=[](int a,int b){N[a]|=bit(b);N[b]|=bit(a);};
   for(int i=0;i<ne;i++){int p=m.f[a[i]][b[i]],q=m.f[b[i]][a[i]];
    if((s|d)>>i&1){if((s>>i&1)&&x<0)x=next;join(p,next);p=next++;}
    if(d>>i&1){join(p,next);p=next++;}join(p,q);}
   ck(next==25&&x>=0);
   if(x!=24){swap(N[x],N[24]);for(auto &m:N)if(bool(m&bit(x))!=bool(m&bit(24)))m^=bit(x)|bit(24);}
   test();return;
  }
  if(pc(need)>2*rem||pc(ps|pd)+pc(pd)<rem)return;
  for(B l=ps|pd;l;l&=l-1){int i=lo(l);B t=B(1)<<i,after=~(t|(t-1));
   if(ps&t)rec(s|t,d,ps&after&~bad[i],pd&after&~share[i],need&~hit[i],rem-1);
   if(rem>=2&&(pd&t))rec(s,d|t,ps&after&~share[i],pd&after&~share[i],need&~hit[i],rem-2);}
 }
};
int main(int argc,char**argv){
 int z=0;for(int i=0;i<256;i++)if(pc(i)==3){palette[z]=i;ix[i]=z++;}
 for(int i=0;i<56;i++)for(int j=0;j<56;j++){int a=pc(palette[i]&palette[j]);
  for(int k=0;k<4;k++)if(k==0||(k==1&&a==0)||(k==2&&a>=1)||(k==3&&a<=2))
   compat[i][k]|=B(1)<<j;}
 int end=0;for(int i=1;i<argc;i++)end=max(end,atoi(argv[i]));
 auto L=levels(end);
 for(int p=1;p<argc;p++){
  int n=atoi(argv[p]),i=0;hist.clear();done=unresolved=strict=by8=0;hashval=14695981039346656037ULL;
  for(;i<int(L[n].size())&&sec()<265;i++)Gen(n,L[n][i]).run();
  cout<<"DUAL "<<n<<" kernels "<<i<<"/"<<L[n].size()<<" exact "<<done<<" optimal eight-atoms "<<by8
   <<" unresolved "<<unresolved<<" strict "<<strict<<" checksum "<<hex<<hashval<<dec<<" hist";
  for(auto [k,v]:hist)cout<<" "<<k.first<<"/"<<k.second<<":"<<v;cout<<" sec "<<sec()<<endl;
 }
}
'''
with tempfile.TemporaryDirectory(prefix="ht25-") as work:
    wd = Path(work)
    (wd / "c.cc").write_text(src)
    subprocess.run([shutil.which("c++") or "g++", "-O3", "-std=c++17", "c.cc", "-o", "c"],
                   cwd=wd, check=True)
    subprocess.run(["./c", "14", "9", "10"], cwd=wd, timeout=278, check=True)
print("standalone source for later independent slices (zlib/base64):")
print(base64.b64encode(zlib.compress(src.encode(), 9)).decode())
```
