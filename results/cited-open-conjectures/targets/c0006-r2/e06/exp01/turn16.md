```python
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import hashlib, shutil, subprocess

# Split on p only. Inside a branch, test whether the necessary perfect
# stars can coexist. A "nonowner" decision does NOT fix the edge to 25:
# it excludes only the conjunction (red to 25 AND red degree exactly 14).
# Save a replayable preorder tree, including the first unresolved leaf.
work = Path(mkdtemp(prefix="mc4-ap8-joint-stars-"))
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
   int cash=8-sum-2*holes(g.R);
   if(cash<0)return false;
   for(int i=0;i<25;i++){
    if(g.B[i]&g.R[i])return false;
    int lim=10+d[i]+cash;
    if(pc(g.B[i])>lim)return false;
    if(pc(g.B[i])==lim)
     for(U q=ALL&~(bit(i)|g.B[i]);q;q&=q-1)g.red(i,fst(q));
    if(pc(g.R[i])==14)
     for(U q=ALL&~(bit(i)|g.R[i]);q;q&=q-1)g.blue(i,fst(q));
   }
  }
  if(!memcmp(&g,&old,sizeof(g)))return true;
 }
}
struct Star{G g;U clique;};
vector<Star> stars[25];
int h,w,first,lab[15],gap[15];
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
 stars[v].push_back({g,cm});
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
 int ranks[7][2]={{0,7},{1,7},{1,6},{2,6},{2,5},{3,6-1},{3,4}};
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
bool compatible(const G&a,const G&b){
 for(int i=0;i<25;i++)if((a.B[i]&b.R[i])|(b.B[i]&a.R[i]))return false;
 return true;
}
void join(G&a,const G&b){
 for(int i=0;i<25;i++){a.B[i]|=b.B[i];a.R[i]|=b.R[i];}
}
using Domains=array<vector<int>,25>;
long long visits=0,closed=0,bills=0,splits=0,edges=0;
FILE*proof;
void token(int x){if(fwrite(&x,sizeof(x),1,proof)!=1)abort();}

// Exact minimum deficit bill given local lower bounds, the possible
// perfect owners, and a still unknown degree for vertex 25.
bool affordable(const G&g,U can,int H){
 int fixed=pc(g.R[24]),maxdeg=min(14,24-pc(g.B[24]));
 for(int d=fixed;d<=maxdeg;d++){
  int cost=14-d+2*H,free=0;
  for(int x=0;x<24;x++){
   int lb=max(0,pc(g.B[x])-10);
   if((g.R[24]&bit(x))&&!(can&bit(x)))lb=max(lb,1);
   cost+=lb;
   if(!((g.R[24]|g.B[24])&bit(x))&&(lb||(can&bit(x))))free++;
  }
  if(cost+max(0,d-fixed-free)<=8)return true;
 }
 return false;
}
bool dfs(G g,const Domains& old,U selected,U excluded){
 visits++;
 if(!close(25,g)){closed++;token(-1);return false;}
 Domains ds;U can=selected;
 int pivot=-1;unsigned best=~0u;
 for(int v=p+1;v<19;v++)if(!((selected|excluded)&bit(v))&&pc(g.B[v])<=10&&!(g.B[v]&(bit(24)|bit(p)))){
  for(int i:old[v])if(compatible(g,stars[v][i].g))ds[v].push_back(i);
  if(ds[v].empty())continue;
  can|=bit(v);
  // Pick a forced-red-to-25 owner first, then the smallest domain.
  unsigned score=ds[v].size()+((g.R[24]&bit(v))?0:100000);
  if(score<best){best=score;pivot=v;}
 }
 int H=holes(g.R);
 if(!affordable(g,can,H)){bills++;token(-2);return false;}
 if(pivot>=0){
  splits++;token(100+pivot);token(ds[pivot].size());
  if(dfs(g,ds,selected,excluded|bit(pivot)))return true;
  for(int i:ds[pivot]){
   token(i);G a=g;join(a,stars[pivot][i].g);
   if(dfs(a,ds,selected|bit(pivot),excluded))return true;
  }
  return false;
 }
 // Finish the actual graph rather than declaring a compatible tuple SAT.
 // Branch on an as-yet uncoloured edge of a most-constrained row.
 int k=-1,j=-1,bestn=26;
 for(int i=0;i<25;i++){
  U q=ALL&~(g.R[i]|g.B[i]|bit(i));
  if(q&&pc(q)<bestn){bestn=pc(q);k=i;j=fst(q);}
 }
 if(k>=0){
  edges++;token(1000+25*k+j);
  G a=g;a.blue(k,j);if(dfs(a,ds,selected,excluded))return true;
  g.red(k,j);return dfs(g,ds,selected,excluded);
 }
 token(-3);
 printf("COMPLETE p=%d MASKS",p+1);
 for(int i=0;i<25;i++)printf(" %x",g.R[i]>>(i+1));
 puts("");fflush(stdout);return true;
}
int main(int argc,char**argv){
 p=atoi(argv[1])-1;generate();
 Domains ds;int count=0;
 for(int v=0;v<25;v++)for(int i=0;i<(int)stars[v].size();i++){ds[v].push_back(i);count++;}
 printf("p=%d generated %d stars\n",p+1,count);fflush(stdout);
 proof=fopen(argv[2],"wb");if(!proof)return 2;
 bool found=dfs(base,ds,0,0);fclose(proof);
 printf("p=%d found=%d nodes=%lld closure-leaves=%lld bill-leaves=%lld star-splits=%lld edge-splits=%lld\n",
        p+1,found,visits,closed,bills,splits,edges);
}
'''
(work/"joint.cc").write_text(src)
cc = shutil.which("c++") or shutil.which("g++")
subprocess.run([cc,"-O3","-march=native","-std=c++17",str(work/"joint.cc"),"-o",str(work/"joint")],check=True)
print("Artifacts",work,"source SHA256",hashlib.sha256(src.encode()).hexdigest(),flush=True)
start=monotonic()
for p in (2,1):
    out=work/f"p{p}.tree"
    try:
        proc=subprocess.run([str(work/"joint"),str(p),str(out)],capture_output=True,
                            timeout=min(136,270-(monotonic()-start)),check=True)
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b"").decode(),"p",p,"incomplete; no exhaustion claim",flush=True)
        continue
    text=proc.stdout.decode()
    print(text.strip(),flush=True)
    with out.open("rb") as f:
        print("tree bytes",out.stat().st_size,"SHA256",hashlib.file_digest(f,"sha256").hexdigest(),
              "elapsed",round(monotonic()-start,1),flush=True)
    for line in text.splitlines():
        if "MASKS" not in line: continue
        from itertools import combinations
        rows=[int(x,16) for x in line.split("MASKS")[1].split()]
        assert len(rows)==25
        def r(i,j):
            a,b=sorted((i,j))
            return rows[a]>>(b-a-1)&1
        four=eight=nr=nb=0
        for a,b,c,d in combinations(range(25),4):
            four+=1;nr+=r(a,b)&r(b,c)&r(c,d)&r(d,a)
        for a,b,c,d,e,f,g,h in combinations(range(25),8):
            eight+=1;nb+=not(r(a,h)|r(h,b)|r(b,g)|r(g,c)|r(c,f)|r(f,d)|r(d,e))
        print("four-sets, red MC4, eight-sets, blue AP8:",four,nr,eight,nb,flush=True)
        assert (four,nr,eight,nb)==(12650,0,1081575,0)
    if "MASKS" in text: break
```
