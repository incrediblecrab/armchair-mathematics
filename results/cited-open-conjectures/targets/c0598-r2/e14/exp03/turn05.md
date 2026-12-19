```python
import os, shutil, subprocess, tempfile
from pathlib import Path

# At 42 edges all residual degrees in G are seven. The zero columns
# induce an independent set in a smallest counterexample: each connected
# component of zero columns is a module. Indeed every nonzero column S
# distinguishes some nonedge ij of A (the complement of A is connected
# since Delta(A)<=3). If its vertex distinguishes adjacent zero columns
# p,q then j,g,i,v,p,q induces P6. A column of size seven is impossible
# since its H degree would be zero. A nonsingleton component-module can
# be reduced to one representative: after projected capture in the module
# one cop guards every exit until a helper reaches an exterior neighbor.
# Thus 7*z<=42, bounding the number of zero columns by six.

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <set>
#include <vector>
using namespace std;
using V=vector<int>;
using Clock=chrono::steady_clock;
int pc(int x){return __builtin_popcount(x);}
int lb(int x){return __builtin_ctz(x);}
int ix[8][8], degA[7], C[15], tar[15], needZero;
int pref[4][128][128]; // unused slots do not affect the encoding
unsigned char bad[4][32768], sub[256][128];
struct Slice{int mask,code;};
vector<Slice> slices[4];
vector<array<unsigned char,128>> imgs;
using D=array<array<unsigned char,15>,15>;
long long tables,choices,rootpass,onepass,pairpass,degreepass,triplepass;
long long possible;
bool pathword[32768];
V cols;
int form(int n,int graph[8]){
 int code=0,k=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++,k++)
 code|=((graph[i]>>j)&1)<<k; return code;
}
void setup(){
 int h[8]={},k=0;
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)ix[i][j]=ix[j][i]=k++;
 array<int,6> p={0,1,2,3,4,5};
 do{
  memset(h,0,sizeof(h));for(int i=1;i<6;i++)h[p[i]]|=1<<p[i-1],h[p[i-1]]|=1<<p[i];
  pathword[form(6,h)]=true;
  for(int s=1;s<=3;s++){
   int r=6-s,code=form(r,h),shift=r*(r-1)/2;
   for(int i=r;i<6;i++)code|=(h[i]&((1<<r)-1))<<shift,shift+=r;
   int t=0,l=0;for(int i=r;i<6;i++)for(int j=i+1;j<6;j++,l++)t|=((h[i]>>j)&1)<<l;
   bad[s][code]|=1<<t;
  }
 }while(next_permutation(p.begin(),p.end()));
 for(int S=1;S<256;S++)for(int u=0;u<128;u++){
  int x=0,l=0;
  for(int i=0;i<8;i++)if(S>>i&1)x|=((u>>i)&1)<<l++;
  sub[S][u]=x;
 }
 array<int,7> q={0,1,2,3,4,5,6};
 do{
  array<unsigned char,128> row={};
  for(int s=1;s<128;s++)row[s]=row[s&(s-1)]|(1<<q[lb(s)]);
  imgs.push_back(row);
 }while(next_permutation(q.begin(),q.end()));
}
int root[8];
int proj(int S){
 int code=0,k=0;
 for(int i=0;i<8;i++)if(S>>i&1)
  for(int j=i+1;j<8;j++)if(S>>j&1)code|=((root[i]>>j)&1)<<k++;
 return code;
}
bool degrees(D &d){
 bool ch;
 do{
  ch=false;
  for(int i=0;i<15;i++){
   int lo=0,hi=0;
   for(int j=0;j<15;j++)if(j!=i){
    if(!d[i][j])return false;
    lo+=d[i][j]==2;hi+=d[i][j]!=1;
   }
   if(lo>tar[i]||hi<tar[i])return false;
   int v=lo==tar[i]?1:hi==tar[i]?2:0;
   if(v)for(int j=0;j<15;j++)if(d[i][j]==3)d[i][j]=d[j][i]=v,ch=true;
  }
 }while(ch);
 return true;
}
void layout(int M){
 choices++;
 for(int i=0;i<7;i++){
  root[i]=128;
  for(int j=0;j<7;j++)if(i!=j && (M>>ix[i][j]&1))root[i]|=1<<j;
 }root[7]=127;
 for(int S=1;S<256;S++)if(pc(S)==6 && pathword[proj(S)])return;
 rootpass++;
 for(int s=1;s<=3;s++)slices[s].clear();
 for(int S=1;S<256;S++){
  int s=6-pc(S);
  if(s<1||s>3)continue;
  slices[s].push_back({S,proj(S)});
 }
 for(auto [S,b]:slices[1])for(int i=0;i<15;i++)if(bad[1][b|(sub[S][C[i]]<<10)])return;
 onepass++;
 D d{};
 for(int i=0;i<15;i++)for(int j=i+1;j<15;j++){
  int v=C[i]||C[j]?3:1;
  for(auto [S,b]:slices[2]){
   v &= ~bad[2][b|(sub[S][C[i]]<<6)|(sub[S][C[j]]<<10)];
   if(!v)return;
  }
  d[i][j]=d[j][i]=v;
 }
 pairpass++;
 if(!degrees(d))return;
 degreepass++;
 struct Tri{int a,b,c,ok;};
 vector<Tri> ts;
 for(int i=0;i<15;i++)for(int j=i+1;j<15;j++)for(int k=j+1;k<15;k++){
  int v=255;
  for(auto [S,b]:slices[3])
   v &= ~bad[3][b|(sub[S][C[i]]<<3)|(sub[S][C[j]]<<6)|(sub[S][C[k]]<<9)];
  if(!v)return;
  if(v!=255)ts.push_back({i,j,k,v});
 }
 bool ch;
 do{
  ch=false;
  for(auto [a,b,c,ok]:ts){
   int x=d[a][b],y=d[a][c],z=d[b][c],v=ok;
   if(x!=3)v&=x==1?85:170;
   if(y!=3)v&=y==1?51:204;
   if(z!=3)v&=z==1?15:240;
   if(!v)return;
   int X=!!(v&85)+2*!!(v&170),Y=!!(v&51)+2*!!(v&204),Z=!!(v&15)+2*!!(v&240);
   if(x!=X||y!=Y||z!=Z)ch=true;
   d[a][b]=d[b][a]=X;d[a][c]=d[c][a]=Y;d[b][c]=d[c][b]=Z;
  }
  if(ch && !degrees(d))return;
 }while(ch);
 triplepass++;
 if(possible++<10){
  printf("survivor %d %d :",needZero,M);for(int c:C)printf(" %d",c);puts("");fflush(stdout);
 }
}
void enumerateA(const V& opt,int pos,int M){
 layout(M);
 for(int j=pos;j<(int)opt.size();j++){
  int i=opt[j]/7,k=opt[j]%7;
  if(degA[i]>=3||degA[k]>=3)continue;
  degA[i]++;degA[k]++;enumerateA(opt,j+1,M|(1<<ix[i][k]));degA[i]--;degA[k]--;
 }
}
void table(const array<int,7>&room){
 int together[7]={};
 for(int s:cols)for(int i=0;i<7;i++)if(s>>i&1)together[i]|=s;
 int M=0;memset(degA,0,sizeof(degA));V opt;
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)if(!(together[i]>>j&1)){
  M|=1<<ix[i][j];degA[i]++;degA[j]++;
 }
 if(*max_element(degA,degA+7)>3)return;
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)
  if(!(M>>ix[i][j]&1)&&degA[i]<3&&degA[j]<3)opt.push_back(i*7+j);
 int k=0;
 for(int s:cols)C[k++]=s;
 for(int i=0;i<7;i++)for(int j=0;j<room[i];j++)C[k++]=1<<i;
 assert(k==15-needZero);while(k<15)C[k++]=0;
 for(int i=0;i<15;i++)tar[i]=7-pc(C[i]);
 tables++;enumerateA(opt,0,M);
}
// Largest column size first. For a fixed size, accept precisely the
// lexicographically minimal sorted layer under the previous layers' stabilizer.
void gen(const array<int,7>&room,int left,int last,const V&layer,const V&group,const V&stab){
 if(!left){table(room);return;}
 for(int r=2;r<=min({last,left+1,6});r++){
  bool fresh=r!=last;const V&G=fresh?stab:group;
  bool seen[128]={};
  for(int s=1;s<127;s++){
   if(pc(s)!=r||(!fresh&&s<layer.back())||seen[s])continue;
   array<int,7> R=room;bool ok=true;
   for(int i=0;i<7;i++)if((s>>i&1)&&--R[i]<0)ok=false;
   if(!ok)continue;
   for(int p:stab){int x=imgs[p][s];seen[x]=true;if(x<s)ok=false;}
   if(!ok)continue;
   V L=fresh?V{}:layer;L.push_back(s);V St;
   for(int p:G){
    array<int,16> x;
    for(int j=0;j<(int)L.size();j++)x[j]=imgs[p][L[j]];
    sort(x.begin(),x.begin()+L.size());
    int z=0;while(z<(int)L.size()&&x[z]==L[z])z++;
    if(z==(int)L.size())St.push_back(p);
    else if(x[z]<L[z]){ok=false;break;}
   }
   if(ok){cols.push_back(s);gen(R,left-(r-1),r,L,G,St);cols.pop_back();}
  }
 }
}
int main(int argc,char**argv){
 setup();V group;for(int i=0;i<5040;i++)group.push_back(i);
 for(needZero=atoi(argv[1]);needZero<=atoi(argv[2]);needZero++){
  tables=choices=rootpass=onepass=pairpass=degreepass=triplepass=possible=0;
  gen({3,3,3,3,3,3,3},6+needZero,7,{},group,group);
  printf("z=%d tables=%lld A=%lld root=%lld one=%lld two_with_zero_independence=%lld degree=%lld three_and_degree=%lld\n",
         needZero,tables,choices,rootpass,onepass,pairpass,degreepass,triplepass);fflush(stdout);
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p/'scan.cc').write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    assert cc, "C++ compiler unavailable"
    subprocess.run([cc,"-std=c++17","-O3","-o",str(p/'scan'),str(p/'scan.cc')],check=True)
    try:
        subprocess.run([str(p/'scan'),"0","6"],timeout=282,check=True)
    except subprocess.TimeoutExpired:
        print("Time limit; only the strata with printed totals are complete.")
```
