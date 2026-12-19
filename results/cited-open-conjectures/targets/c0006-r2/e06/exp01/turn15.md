```python
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import hashlib, shutil, subprocess

# Test simultaneous perfect stars, rather than counting individual stars.
# Two stars can coexist only if all edge colours forced by their closures
# are consistent. An avoiding graph needs a clique of >=6 compatible stars
# with DISTINCT owners. Iteratively remove a star if it cannot participate.
work = Path(mkdtemp(prefix="mc4-ap8-star-support-"))
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
using U=uint32_t; using L=uint64_t;
const U ALL=(1u<<25)-1;
U bit(int i){return 1u<<i;}
int pc(U x){return __builtin_popcount(x);}
int fst(U x){return __builtin_ctz(x);}
U arc(int i,int j){return (bit(j)-1)&~(bit(i+1)-1);}
struct G{
 U B[25]={},R[25]={};
 void blue(int i,int j){B[i]|=bit(j);B[j]|=bit(i);}
 void red(int i,int j){R[i]|=bit(j);R[j]|=bit(i);}
};
void blockers(int n,const U *B,U *hit){
 int l[26][26]={},r[26][26]={},o[26][26]={},e[26][26]={};
 memset(hit,0,25*sizeof(U));
 for(int i=0;i<n;i++)l[i][i]=r[i][i]=1;
 for(int d=1;d<n;d++)for(int i=0,j=d;j<n;i++,j++){
  bool z=B[i]&bit(j);
  l[i][j]=max(l[i][j-1],z?1+r[i+1][j]:1);
  r[i][j]=max(r[i+1][j],z?1+l[i][j-1]:1);
 }
 for(int d=n-1;d;d--)for(int i=0,j=d;j<n;i++,j++){
  int a=max(1,o[i][j+1]),b=i?e[i-1][j]:0;
  if(j+1<n&&(B[i]&bit(j+1))&&e[i][j+1])a=max(a,1+e[i][j+1]);
  if(i&&(B[i-1]&bit(j)))b=max(b,1+o[i-1][j]);
  o[i][j]=a;e[i][j]=b;
  if(min(a,7)+r[i+1][j]>=8||(b&&min(b,6)+l[i][j-1]>=8)){
   hit[i]|=bit(j);hit[j]|=bit(i);
  }
 }
}
int p;
int holes(const U R[]){
 U a[25],b[25];
 for(int i=0;i<25;i++)a[i]=ALL&~(R[i]|bit(i));
 int h=0,lo=0,hi=24;
 for(int k=0;k<6;k++){
  memset(b,0,sizeof(b));
  if(k%2==0){
   for(int j=lo+1;j<=hi;j++){
    U z=a[j]&arc(lo-1,j);
    if(!z)h++;
    else for(z&=z-1;z;z&=z-1){int i=fst(z);b[j]|=bit(i);b[i]|=bit(j);}
   }
   lo++;
  }else{
   for(int i=lo;i<hi;i++){
    U z=a[i]&arc(i,hi+1);
    if(!z)h++;
    else for(z^=bit(31-__builtin_clz(z));z;z&=z-1){int j=fst(z);b[i]|=bit(j);b[j]|=bit(i);}
   }
   hi--;
  }
  memcpy(a,b,sizeof(a));
 }
 return h;
}
bool close(int n,G &g){
 U univ=bit(n)-1,hit[25];
 for(;;){
  G old=g;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   U in=arc(i,j),out=univ&~(in|bit(i)|bit(j)),c=g.R[i]&g.R[j];
   if((c&in)&&(c&out))return false;
   U ban=(c&in)?out:(c&out)?in:0;
   for(U q=g.R[i]&ban;q;q&=q-1)g.blue(j,fst(q));
   for(U q=g.R[j]&ban;q;q&=q-1)g.blue(i,fst(q));
  }
  blockers(n,g.B,hit);
  int d[25]={},sum=0;
  for(int i=0;i<n;i++){
   g.R[i]|=hit[i];
   if((g.B[i]&g.R[i])||pc(g.R[i])>14)return false;
   d[i]=max(0,pc(g.B[i])-10);sum+=d[i];
  }
  if(sum>8)return false;
  if(n==25){
   U poss[25];
   for(int i=0;i<n;i++)poss[i]=ALL&~(bit(i)|g.R[i]);
   blockers(25,poss,hit);
   for(int i=0;i<n;i++){
    U keep=i==24?(bit(p)-1):i<p?bit(24):0;
    g.B[i]|=ALL&~(bit(i)|hit[i]|keep);
   }
   int h=holes(g.R);
   if(sum+2*h>8)return false;
   for(int i=0;i<n;i++){
    if(g.B[i]&g.R[i])return false;
    if(pc(g.B[i])>=10+d[i]+8-sum-2*h){
     if(pc(g.B[i])>10+d[i]+8-sum-2*h)return false;
     for(U q=ALL&~(bit(i)|g.B[i]);q;q&=q-1)g.red(i,fst(q));
    }
    if(pc(g.R[i])==14)for(U q=ALL&~(bit(i)|g.R[i]);q;q&=q-1)g.blue(i,fst(q));
   }
  }
  if(!memcmp(&g,&old,sizeof(g)))return true;
 }
}
struct Star{G g;U clique;bool live=true;};
vector<Star> stars[25];
int h,w,first,lab[15],gap[15];U cb,rb;
G small,base;
struct Ty{bool ok;U b,r;};Ty ty[15][2];
void types(){
 for(int t=0;t<15;t++)for(int s=0;s<2;s++){
  G a;auto f=[&](int i){return i+(i>=t);};
  for(int i=0;i<15;i++)for(int j=i+1;j<15;j++){
   if(small.B[i]&bit(j))a.blue(f(i),f(j));
   if(small.R[i]&bit(j))a.red(f(i),f(j));
  }
  a.blue(t,f(h));
  for(int i=0;i<15;i++)if(i!=h){
   bool in=min(t,f(h))<f(i)&&f(i)<max(t,f(h));
   if(in!=bool(s))a.blue(t,f(i));
  }
  Ty z={close(16,a),0,0};
  if(z.ok)for(int i=0;i<15;i++){
   if(a.B[t]&bit(f(i)))z.b|=bit(i);
   if(a.R[t]&bit(f(i)))z.r|=bit(i);
  }
  ty[t][s]=z;
 }
}
U lift(U a){U z=0;for(;a;a&=a-1)z|=bit(lab[fst(a)]);return z;}
void finish(){
 G g=base;int v=lab[h];U cm=0;
 for(int i=0;i<15;i++){
  int j=lab[i];g.B[j]|=lift(small.B[i]);g.R[j]|=lift(small.R[i]);
  if(i!=h&&((w>>(i-(i>h)))&1)==((w>>13)&1))cm|=bit(j);
 }
 for(int t=0;t<15;t++)if(gap[t]){
  Ty z[2];copy(ty[t],ty[t]+2,z);
  for(auto &k:z)if(k.ok){k.b=lift(k.b);k.r=lift(k.r);}
  for(int x=lab[t]-gap[t];x<lab[t];x++){
   U fb=ALL,fr=ALL;bool ok=false;
   for(auto k:z)if(k.ok&&!(k.b&g.R[x])&&!(k.r&g.B[x])){ok=true;fb&=k.b;fr&=k.r;}
   if(!ok)return;
   for(U q=fb;q;q&=q-1)g.blue(x,fst(q));
   for(U q=fr;q;q&=q-1)g.red(x,fst(q));
  }
 }
 if(!close(25,g))return;
 U possible=0;
 for(int x=p+1;x<19;x++)if(!(g.B[x]&(bit(p)|bit(24)))&&pc(g.B[x])<=10)possible|=bit(x);
 if(pc(possible)<6+2*holes(g.R))return;
 stars[v].push_back({g,cm,true});
}
void place(int t,int pos,int left,int v){
 if(t==15){if(!left)finish();return;}
 int start=0,stop=left;
 if(t==14)start=stop=left;
 if(t==first)start=stop=p-pos;
 if(start<0||stop>left)return;
 for(int k=start;k<=stop;k++){
  if(k&&!ty[t][0].ok&&!ty[t][1].ok)continue;
  int j=pos+k;
  if(t==h&&(j<=p||j>=19||(base.B[p]&bit(j))||(base.B[24]&bit(j))))continue;
  if(t!=h&&t!=first&&j==p)continue;
  if((t<h&&j>=19)||(t<first&&j>=p))continue;
  int vv=t==h?j:v;
  if(t!=h&&vv>=0&&(base.B[vv]&bit(j)))continue;
  if(t==h){bool bad=false;for(int i=0;i<t;i++)bad|=bool(base.B[j]&bit(lab[i]));if(bad)continue;}
  lab[t]=j;gap[t]=k;place(t+1,j+1,left-k,vv);
 }
}
void generate(){
 int ranks[7][2]={{0,7},{1,7},{1,6},{2,6},{2,5},{3,5},{3,4}};
 for(int i=0;i<24;i++)for(int j=i+1;j<25;j++){
  bool can=false;for(auto &ab:ranks)if(i>=ab[0]&&j-i>=ab[1]-ab[0]&&24-j>=7-ab[1])can=true;
  if(!can&&!(j==24&&i<p))base.blue(i,j);
 }
 base.blue(p,24);
 for(int i=0;i<p;i++){base.red(i,24);base.blue(i,p);}
 for(h=1;h<=13;h++)for(w=0;w<16384;w++){
  if(pc(w)!=7)continue;
  int f=0;while(((w>>f)&1)!=((w>>13)&1))f++;first=f+(f>=h);
  if(first>p)continue;
  small=G{};
  for(int i=0;i<15;i++)for(int j=i+1;j<15;j++){
   if(i==h||j==h){small.red(i,j);continue;}
   int a=i-(i>h),b=j-(j>h);if(i<h&&h<j)swap(a,b);
   if(!(w>>a&1)||(w>>b&1))small.blue(i,j);
  }
  if(close(15,small)){types();place(0,0,10,-1);}
 }
}
int eid[25][25];
struct Block{ L conflict[600]={},alive=0; };
vector<Block> blocks[25];
void index_all(){
 int k=0;for(int i=0;i<25;i++)for(int j=i+1;j<25;j++)eid[i][j]=eid[j][i]=k++;
 for(int v=0;v<25;v++){
  auto &ss=stars[v];auto &bb=blocks[v];bb.resize((ss.size()+63)/64);
  for(int t=0;t<(int)ss.size();t++){
   auto &b=bb[t/64];L m=1ull<<(t%64);b.alive|=m;
   const G &g=ss[t].g;
   for(int i=0;i<25;i++)for(int j=i+1;j<25;j++){
    if(g.B[i]&bit(j))b.conflict[eid[i][j]]|=m;
    if(g.R[i]&bit(j))b.conflict[300+eid[i][j]]|=m;
   }
  }
 }
}
void keys(const G &g,int x,int v,vector<int>& k){
 k.clear(); U seen=0;
 // Scan the two exact stars first; these rows discriminate quickly.
 int order[29]={x,v,24,p};for(int i=0;i<25;i++)order[4+i]=i;
 for(int i:order){
  if(seen&bit(i))continue;
  seen|=bit(i);
  for(U q=g.R[i]&~seen;q;q&=q-1)k.push_back(eid[i][fst(q)]);
  for(U q=g.B[i]&~seen;q;q&=q-1)k.push_back(300+eid[i][fst(q)]);
 }
}
bool support(const G &g,int x,int v){
 if(pc(g.B[x])>10||(g.B[x]&(bit(p)|bit(24))))return false;
 vector<int> k;keys(g,x,v,k);
 for(const auto &b:blocks[x]){
  L a=b.alive;
  for(int idx:k){a&=~b.conflict[idx];if(!a)break;}
  if(a)return true;
 }
 return false;
}
bool prune(Star &s,int v){
 const G &g=s.g;int H=holes(g.R);
 U can=bit(v);
 for(int x=p+1;x<19;x++)if(x!=v&&!stars[x].empty()&&support(g,x,v))can|=bit(x);
 if(pc(can)<6+2*H)return true;
 // Pay for deficient vertices and for each red neighbour of 25 which
 // cannot be perfect. Try every still-possible red degree of 25.
 int fixed=pc(g.R[24]),maxdeg=min(14,24-pc(g.B[24]));
 for(int d=fixed;d<=maxdeg;d++){
  int bill=14-d+2*H,free_nonperfect=0,free_perfect=0;
  for(int x=0;x<24;x++){
   int lb=max(0,pc(g.B[x])-10);bool avail=can&bit(x);
   if((g.R[24]&bit(x))&&!avail)lb=max(lb,1);
   bill+=lb;
   if(!((g.R[24]|g.B[24])&bit(x))){
    if(lb||avail)free_perfect++;else free_nonperfect++;
   }
  }
  if(bill+max(0,d-fixed-free_perfect)<=8)return false;
 }
 return true;
}
int main(int argc,char**argv){
 p=atoi(argv[1])-1;generate();index_all();
 for(int pass=0;;pass++){
  int alive=0;vector<pair<int,int>> del;
  for(int v=0;v<25;v++)for(int t=0;t<(int)stars[v].size();t++)if(stars[v][t].live){
   alive++;if(prune(stars[v][t],v))del.push_back({v,t});
  }
  printf("p=%d pass=%d input=%d removed=%zu remaining=%zu\n",p+1,pass,alive,del.size(),alive-del.size());fflush(stdout);
  for(auto [v,t]:del){stars[v][t].live=false;blocks[v][t/64].alive&=~(1ull<<(t%64));}
  if(del.empty())break;
 }
 FILE*f=fopen(argv[2],"wb");if(!f)return 2;
 printf("remaining by owner:");
 for(int v=0;v<25;v++){int count=0;for(auto &s:stars[v])if(s.live){
  U rec[3]={(U)v+1,s.g.R[v],s.clique};fwrite(rec,sizeof(U),3,f);count++;
 }printf(" %d",count);}
 puts("");fclose(f);
}
'''
(work/"support.cc").write_text(src)
cc=shutil.which("c++") or shutil.which("g++")
subprocess.run([cc,"-O3","-march=native","-std=c++17",str(work/"support.cc"),"-o",str(work/"support")],check=True)
print("Artifacts",work,"source SHA256",hashlib.sha256(src.encode()).hexdigest(),flush=True)
start=monotonic()
for p in (2,1):
    out=work/f"p{p}.supported"
    left=270-(monotonic()-start)
    if left<5:break
    try:
        subprocess.run([str(work/"support"),str(p),str(out)],check=True,timeout=left)
    except subprocess.TimeoutExpired:
        print("p",p,"incomplete; no exhaustion claim",flush=True)
        break
    print("p",p,"table SHA256",hashlib.sha256(out.read_bytes()).hexdigest(),
          "elapsed",round(monotonic()-start,2),flush=True)
```
