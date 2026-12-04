```python
import subprocess, tempfile, shutil
from pathlib import Path

# Finish the 42-edge tables. Cache all local path constraints by the
# isomorphism class of A, not by the labelled A-edge mask. Independently
# of the degree equations, the nonzero columns induce exactly 42-7z
# edges, where z is the number of zero columns.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <unordered_map>
#include <set>
using namespace std;
using V=vector<int>;
using D=array<array<unsigned char,15>,15>;
int pc(int s){return __builtin_popcount(s);}
int bit(int s){return __builtin_ctz(s);}
int ix[7][7],edge[21][2],im[5040][128],inv[5040],rid[1<<21],perm[1<<21];
unsigned char bad[4][32768],subm[256][128];
bool pathword[32768];
struct Root{
 int mask; bool good; array<bool,128> unary{};
 array<array<unsigned char,128>,128> pair{};
 V tm,tc;
};
vector<Root> roots;
unordered_map<int,int> tripcache;
int pr(const int*h,int S){
 int v=0,k=0;
 for(int i=0;i<8;i++)if(S>>i&1)for(int j=i+1;j<8;j++)if(S>>j&1)v|=((h[i]>>j)&1)<<k++;
 return v;
}
void setup(){
 int k=0;
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){edge[k][0]=i;edge[k][1]=j;ix[i][j]=ix[j][i]=k++;}
 array<int,6> p={0,1,2,3,4,5};
 do{
  int h[8]={};
  for(int i=1;i<6;i++)h[p[i]]|=1<<p[i-1],h[p[i-1]]|=1<<p[i];
  pathword[pr(h,63)]=true;
  for(int s=1;s<=3;s++){
   int r=6-s,mask=(1<<r)-1,b=pr(h,mask),k=r*(r-1)/2;
   for(int i=r;i<6;i++)b|=(h[i]&mask)<<k,k+=r;
   bad[s][b]|=1<<pr(h,63^mask);
  }
 }while(next_permutation(p.begin(),p.end()));
 for(int S=1;S<256;S++)for(int u=0;u<128;u++){
  int x=0,l=0;
  for(int i=0;i<8;i++)if(S>>i&1)x|=((u>>i)&1)<<l++;
  subm[S][u]=x;
 }
 array<int,7> q={0,1,2,3,4,5,6};
 vector<array<int,7>> perms;
 do{int j=perms.size();perms.push_back(q);
  for(int s=1;s<128;s++)im[j][s]=im[j][s&(s-1)]|1<<q[bit(s)];
 }while(next_permutation(q.begin(),q.end()));
 for(int i=0;i<5040;i++){
  for(int j=0;j<7;j++)q[perms[i][j]]=j;
  inv[i]=lower_bound(perms.begin(),perms.end(),q)-perms.begin();
 }
 fill(rid,rid+(1<<21),-1);
 for(int m=0;m<1<<21;m++){
  if(rid[m]>=0)continue;
  int deg[7]={},h[8]={128,128,128,128,128,128,128,127};V ed;
  bool ok=true;
  for(int t=m;t;t&=t-1){int k=bit(t),a=edge[k][0],b=edge[k][1];
   if(++deg[a]>3||++deg[b]>3){ok=false;break;}
   h[a]|=1<<b;h[b]|=1<<a;ed.push_back(k);
  }
  if(!ok)continue;
  int id=roots.size();
  for(int j=0;j<5040;j++){
   int mm=0;for(int k:ed)mm|=1<<ix[perms[j][edge[k][0]]][perms[j][edge[k][1]]];
   if(rid[mm]<0){rid[mm]=id;perm[mm]=inv[j];}
  }
  roots.emplace_back();auto &R=roots.back();R.mask=m;R.good=true;R.unary.fill(true);
  for(auto &row:R.pair)row.fill(3);
  for(int S=1;S<256;S++){
   int n=pc(S),b=pr(h,S);
   if(n==6&&pathword[b])R.good=false;
   if(n==5)for(int u=0;u<128;u++)if(bad[1][b|(subm[S][u]<<10)])R.unary[u]=false;
   if(n==4)for(int u=0;u<128;u++)for(int v=0;v<=u;v++)
    R.pair[u][v]&=~bad[2][b|(subm[S][u]<<6)|(subm[S][v]<<10)];
   if(n==3){R.tm.push_back(S);R.tc.push_back(b);}
  }
 }
}
int trip(int id,int a,int b,int c){
 // Columns are in nonincreasing order, preserving the edge-bit ordering.
 int key=(id<<21)|(a<<14)|(b<<7)|c;
 auto it=tripcache.find(key);if(it!=tripcache.end())return it->second;
 int v=255;auto &R=roots[id];
 for(int i=0;i<(int)R.tm.size();i++){int S=R.tm[i];
  v&=~bad[3][R.tc[i]|(subm[S][a]<<3)|(subm[S][b]<<6)|(subm[S][c]<<9)];
 }
 return tripcache[key]=v;
}
int z,C[15],C0[15],degA[7],nr,tar[15],rootmask; V cols;
long long tables,layouts,npack,pass,exact,partnodes,leaves,freeleaves,nofold,resistant,unresolved;
set<array<unsigned char,16>> processed;
struct Tri{int a,b,c,v;};vector<Tri> ts;
int gd[23],may[23],ad[23];
bool tighten(D &d,bool tris){
 bool changed;
 do{
  changed=false;
  for(int i=0;i<=15;i++){
   int lo=0,hi=0,k=i==15?42-7*z:tar[i];
   if(i<15){
    for(int j=0;j<15;j++)if(j!=i){int v=d[i][j];lo+=v==2;hi+=v!=1;}
   }else{
    for(int a=0;a<nr;a++)for(int b=a+1;b<nr;b++){int v=d[a][b];lo+=v==2;hi+=v!=1;}
   }
   if(lo>k||hi<k)return false;
   int t=lo==k?1:hi==k?2:0;
   if(!t||lo==hi)continue;
   if(i<15){for(int j=0;j<15;j++)if(d[i][j]==3)d[i][j]=d[j][i]=t;}
   else{for(int a=0;a<nr;a++)for(int b=a+1;b<nr;b++)if(d[a][b]==3)d[a][b]=d[b][a]=t;}
   changed=true;
  }
  if(tris)for(auto [a,b,c,ok]:ts){
   int x=d[a][b],y=d[a][c],w=d[b][c],v=ok;
   if(x!=3)v&=x==1?85:170;if(y!=3)v&=y==1?51:204;if(w!=3)v&=w==1?15:240;
   if(!v)return false;
   int X=!!(v&85)+2*!!(v&170),Y=!!(v&51)+2*!!(v&204),W=!!(v&15)+2*!!(v&240);
   if(x!=X||y!=Y||w!=W)changed=true;
   d[a][b]=d[b][a]=X;d[a][c]=d[c][a]=Y;d[b][c]=d[c][b]=W;
  }
 }while(changed);
 return true;
}
bool pext(int v,int allow,int left){
 int t=ad[v]&allow;if(left==1)return t;
 int next=allow&~may[v]&~(1<<v);
 for(;t;t&=t-1)if(pext(bit(t),next,left-1))return true;
 return false;
}
bool twowin(){
 int N[15],W[15][15],f[15][15],m[15][15];
 for(int i=0;i<15;i++)N[i]=(ad[i] & 32767)|(1<<i);
 for(int i=0;i<15;i++)for(int j=0;j<15;j++)W[i][j]=N[i]|N[j];
 while(true){
  for(int i=0;i<15;i++)for(int j=0;j<15;j++){
   if(W[i][j]==32767)return true;
   int v=0;for(int k=0;k<15;k++)if(!(N[k]&~W[i][j]))v|=1<<k;f[i][j]=v;
  }
  for(int i=0;i<15;i++)for(int j=0;j<15;j++){
   int v=0;for(int t=N[i];t;t&=t-1)v|=f[bit(t)][j];m[i][j]=v;
  }
  bool ch=false;
  for(int i=0;i<15;i++)for(int j=0;j<15;j++){
   int v=W[i][j];for(int t=N[j];t;t&=t-1)v|=m[i][bit(t)];
   if(v!=W[i][j])ch=true;W[i][j]=v;
  }
  if(!ch)return false;
 }
}
void printcase(const char* label){
 printf("%s %d :",label,rootmask);for(int c:C)printf(" %d",c);puts("");fflush(stdout);
}
int nodes;
bool dfs(D d){
 if(++nodes>20000)return false;
 partnodes++;
 if(!tighten(d,true))return true;
 copy(gd,gd+23,ad);copy(gd,gd+23,may);
 int x=-1,y=-1,best=999;
 for(int i=0;i<15;i++)for(int j=i+1;j<15;j++){
  if(d[i][j]&2)may[i]|=1<<j,may[j]|=1<<i;
  if(d[i][j]==2)ad[i]|=1<<j,ad[j]|=1<<i;
 }
 for(int i=0;i<15;i++){
  int m=(may[i]^ad[i])&32767;
  if(m&&pc(m)<best){best=pc(m);x=i;y=bit(m);}
 }
 if(x<0)leaves++;
 // Only use definite edges and definite nonedges in a path.
 for(int i=0;i<23;i++)if(pext(i,8388607^(1<<i),5))return true;
 if(x<0)freeleaves++;
 // Necessary for a smallest counterexample: N(u) not contained in N[v].
 for(int i=0;i<23;i++)for(int j=0;j<23;j++)
  if(i!=j && !(may[i]&~(ad[j]|(1<<j))))return true;
 // Two stationary choices must not already dominate the residual.
 for(int i=0;i<15;i++)for(int j=i;j<15;j++)
  if(!((~(ad[i]|ad[j]|(1<<i)|(1<<j)))&32767))return true;
 if(x<0){
  nofold++;
  if(!twowin()){
   resistant++;printcase("resistant");
   printf("H");for(int i=0;i<15;i++)printf(" %d",ad[i]&32767);puts("");fflush(stdout);
  }
  return true;
 }
 d[x][y]=d[y][x]=1;if(!dfs(d))return false;
 d[x][y]=d[y][x]=2;return dfs(d);
}
void layout(int M){
 layouts++;int id=rid[M];assert(id>=0);auto &R=roots[id];if(!R.good)return;
 int p=perm[M];
 for(int i=0;i<15;i++){C[i]=im[p][C0[i]];if(!R.unary[C[i]])return;}
 sort(C,C+15,greater<int>());D d{};
 for(int i=0;i<15;i++){tar[i]=7-pc(C[i]);
  for(int j=0;j<i;j++){
   int v=R.pair[C[j]][C[i]];if(!C[j])v&=1;
   if(!v)return;d[i][j]=d[j][i]=v;
  }
 }
 if(!tighten(d,false))return;
 npack++;
 array<unsigned char,16> key;
 copy(C,C+15,key.begin());assert(id<256);key[15]=id;
 if(!processed.insert(key).second)return;
 ts.clear();
 for(int i=0;i<15;i++)for(int j=i+1;j<15;j++)for(int k=j+1;k<15;k++){
  int v=trip(id,C[i],C[j],C[k]);
  // A triple footprint with a vertex adjacent to both others loses
  // the one-entrance game. For its three internal edges allow <=1.
  if(C[i]&C[j]&C[k])v&=23;
  if(!v)return;if(v!=255)ts.push_back({i,j,k,v});
 }
 if(!tighten(d,true))return;pass++;
 // Check which of the possible 7-neighborhoods can occur at a zero
 // column. Zero vertices must have distinct neighborhoods (no fold).
 int opts=0;
 for(int b=0;b<(1<<nr);b++)if(pc(b)==7){
  bool ok=true;D w=d;
  for(int i=0;i<nr;i++){int v=1+((b>>i)&1);
   if(!(v&d[i][nr])){ok=false;break;}w[i][nr]=w[nr][i]=v;
  }
  if(ok&&tighten(w,true)&&++opts>=z)break;
 }
 if(opts<z)return;exact++;
 fill(gd,gd+23,0);
 for(int i=0;i<15;i++)for(int j=0;j<7;j++)if(C[i]>>j&1)gd[i]|=1<<(15+j),gd[15+j]|=1<<i;
 for(int i=0;i<7;i++)gd[15+i]|=1<<22,gd[22]|=1<<(15+i);
 rootmask=R.mask;
 for(int t=rootmask;t;t&=t-1){int k=bit(t),a=edge[k][0]+15,b=edge[k][1]+15;gd[a]|=1<<b;gd[b]|=1<<a;}
 nodes=0;if(!dfs(d)){unresolved++;if(unresolved<=12)printcase("node-limit");}
}
void avec(const V&opt,int pos,int M){
 layout(M);
 for(int j=pos;j<(int)opt.size();j++){
  int k=opt[j],a=edge[k][0],b=edge[k][1];
  if(degA[a]==3||degA[b]==3)continue;
  degA[a]++;degA[b]++;avec(opt,j+1,M|1<<k);degA[a]--;degA[b]--;
 }
}
void table(const array<int,7>&room){
 int together[7]={};
 for(int s:cols)for(int t=s;t;t&=t-1)together[bit(t)]|=s;
 int M=0;fill(degA,degA+7,0);V opt;
 for(int k=0;k<21;k++){int a=edge[k][0],b=edge[k][1];if(!(together[a]>>b&1)){
  M|=1<<k;degA[a]++;degA[b]++;
 }}
 if(*max_element(degA,degA+7)>3)return;
 for(int k=0;k<21;k++)if(!(M>>k&1)&&degA[edge[k][0]]<3&&degA[edge[k][1]]<3)opt.push_back(k);
 int k=0;for(int s:cols)C0[k++]=s;
 for(int i=0;i<7;i++)for(int j=0;j<room[i];j++)C0[k++]=1<<i;
 assert(k==nr);while(k<15)C0[k++]=0;
 tables++;avec(opt,0,M);
}
void gen(const array<int,7>&room,int left,int last,const V&layer,const V&group,const V&stab){
 if(!left){table(room);return;}
 for(int r=2;r<=min({last,left+1,6});r++){
  bool fresh=r!=last;const V&G=fresh?stab:group;bool seen[128]={};
  for(int s=1;s<127;s++){
   if(pc(s)!=r||(!fresh&&s<layer.back())||seen[s])continue;
   array<int,7> R=room;bool ok=true;
   for(int t=s;t;t&=t-1)if(--R[bit(t)]<0)ok=false;
   if(!ok)continue;
   for(int p:stab){int x=im[p][s];seen[x]=true;if(x<s)ok=false;}
   if(!ok)continue;
   V L=fresh?V{}:layer;L.push_back(s);V St;
   for(int p:G){
    array<int,16>x;for(int j=0;j<(int)L.size();j++)x[j]=im[p][L[j]];
    sort(x.begin(),x.begin()+L.size());
    int z=0;while(z<(int)L.size()&&x[z]==L[z])z++;
    if(z==(int)L.size())St.push_back(p);else if(x[z]<L[z]){ok=false;break;}
   }
   if(ok){cols.push_back(s);gen(R,left-r+1,r,L,G,St);cols.pop_back();}
  }
 }
}
int main(){
 setup();printf("subcubic root types %zu\n",roots.size());fflush(stdout);
 V group;for(int i=0;i<5040;i++)group.push_back(i);
 for(z=3;z<=6;z++){
  nr=15-z;tables=layouts=npack=pass=exact=partnodes=leaves=freeleaves=nofold=resistant=unresolved=0;
  processed.clear();
  gen({3,3,3,3,3,3,3},6+z,7,{},group,group);
  printf("z=%d tables=%lld layouts=%lld degree_budget=%lld distinct_keys=%zu trip=%lld distinct_zero_options=%lld DFS_nodes=%lld fixed_leaves=%lld P6free_leaves=%lld fold_and_domination_pass=%lld resistant=%lld unfinished=%lld\n",
   z,tables,layouts,npack,processed.size(),pass,exact,partnodes,leaves,freeleaves,nofold,resistant,unresolved);fflush(stdout);
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/'scan.cc').write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(p/'scan.cc'),"-o",str(p/'scan')],check=True)
    try:
        subprocess.run([str(p/'scan')],check=True,timeout=279)
    except subprocess.TimeoutExpired:
        print("Only strata with a totals line finished.")
```
