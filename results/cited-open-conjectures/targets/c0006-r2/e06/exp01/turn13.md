```python
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import subprocess, shutil, hashlib, gzip

work = Path(mkdtemp(prefix="mc4-ap8-owner-closure-"))
src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
using namespace std;
using U=unsigned;
const U ALL=(1u<<25)-1;
U b(int i){return 1u<<i;}
int pc(U x){return __builtin_popcount(x);}
U below(int i){return b(i)-1;}
U arc(int i,int j){return below(j)&~below(i+1);}
struct Graph{
 U B[25]={},R[25]={};
 void blue(int i,int j){B[i]|=b(j);B[j]|=b(i);}
 void red(int i,int j){R[i]|=b(j);R[j]|=b(i);}
};
int gap[8]={64,96,48,24,8,12,6,3};
int p,cl[7],owner; U cm;
long long rejected[10]={},passes=0,tested=0;
bool fail(int k){rejected[k]++;return false;}

// All edges that would complete some AP8 if blue. Inner lengths include
// their starting vertex. Outer position maxima can be shortened by two
// by discarding the two outermost vertices.
void blockers(const U B[],U out[]){
 int L[26][26]={},Q[26][26]={},odd[26][26]={},even[26][26]={};
 memset(out,0,25*sizeof(U));
 for(int i=0;i<25;i++)L[i][i]=Q[i][i]=1;
 for(int d=1;d<25;d++)for(int i=0;i+d<25;i++){
  int j=i+d;
  bool blue=B[i]&b(j);
  L[i][j]=max(L[i][j-1],blue?1+Q[i+1][j]:1);
  Q[i][j]=max(Q[i+1][j],blue?1+L[i][j-1]:1);
 }
 for(int d=24;d;d--)for(int i=0;i+d<25;i++){
  int j=i+d;
  int o=max(1,odd[i][j+1]),e=i?even[i-1][j]:0;
  if(j<24&&(B[i]&b(j+1))&&even[i][j+1])o=max(o,1+even[i][j+1]);
  if(i&&(B[i-1]&b(j)))e=max(e,1+odd[i-1][j]);
  odd[i][j]=o;even[i][j]=e;
  if(min(o,7)+Q[i+1][j]>=8||(e&&min(e,6)+L[i][j-1]>=8)){
   out[i]|=b(j);out[j]|=b(i);
  }
 }
}

// Exact feasibility for the necessary degree inequalities. Each uncovered
// pair needs at least one further unit of deficit at one of its endpoints.
bool cover(int d[],const int need[][25],int cash){
 int a=-1,c=-1,w=0;
 for(int i=0;i<25;i++)for(int j=i+1;j<25;j++){
  int k=need[i][j]-d[i]-d[j];
  if(k>w){a=i;c=j;w=k;}
 }
 if(!w)return true;
 if(w>cash)return false;
 for(int left=0;left<=w;left++){
  d[a]+=left;d[c]+=w-left;
  bool ok=cover(d,need,cash-w);
  d[a]-=left;d[c]-=w-left;
  if(ok)return true;
 }
 return false;
}

bool close(Graph g){
 for(int iter=0;;iter++){
  Graph old=g;
  // All red neighbours of x among the seven must lie on one side of
  // chord (x,owner). At least one of the insertion targets must be red.
  for(int x=0;x<25;x++)if(x!=owner&&!(cm&b(x))){
   int t=lower_bound(cl,cl+7,x)-cl;
   U target=0;
   for(int k=0;k<7;k++)if(gap[t]&(1<<k))target|=b(cl[k]);
   U ins=arc(min(x,owner),max(x,owner))&cm;
   U valid=0,required=0;int choices=0;
   for(U side:{ins,cm^ins}){
    U can=side&~g.B[x],hit=target&can;
    if(!hit||(g.R[x]&cm&~can))continue;
    valid|=can;
    U must=pc(hit)==1?hit:0;
    required=choices?(required&must):must;
    choices++;
   }
   if(!choices)return fail(0);
   for(U todo=cm&~valid;todo;todo&=todo-1)g.blue(x,__builtin_ctz(todo));
   for(U todo=required;todo;todo&=todo-1)g.red(x,__builtin_ctz(todo));
  }
  int d[25]={},budget=8,need[25][25]={};
  U po[25]={},pi[25]={},fo[25]={},fi[25]={};
  U extra[25]={};
  for(int i=0;i<25;i++){
   if(g.B[i]&g.R[i])return fail(1);
   d[i]=max(0,pc(g.B[i])-10);budget-=d[i];
   if(pc(g.R[i])>14||budget<0)return fail(2);
  }
  for(int i=0;i<25;i++)for(int j=i+1;j<25;j++){
   U I=arc(i,j),O=ALL&~(I|b(i)|b(j));
   U common=g.R[i]&g.R[j];
   bool in=common&I,out=common&O;
   if(in&&out)return fail(3);
   U forbidden=in?O:out?I:0;
   extra[i]|=g.R[j]&forbidden;extra[j]|=g.R[i]&forbidden;
   if(!(g.B[i]&b(j))){
    if(!in){po[i]|=b(j);pi[j]|=b(i);}
    if(!out){po[j]|=b(i);pi[i]|=b(j);}
    if(g.R[i]&b(j)){
     if(in){fo[j]|=b(i);fi[i]|=b(j);}
     if(out){fo[i]|=b(j);fi[j]|=b(i);}
    }
   }
   U ai=ALL&~(b(i)|g.B[i]),aj=ALL&~(b(j)|g.B[j]),u=ai&aj;
   int inside=pc(u&I),outside=pc(u&O);
   int top=pc(ai|aj)+(in?inside:out?outside:max(inside,outside));
   need[i][j]=max(0,28-top);
   if(need[i][j]>d[i]+d[j]+budget)return fail(4);
  }
  for(int i=0;i<25;i++){
   if(pc(fo[i])>7||pc(fi[i])>7)return fail(5);
   int stronger=max({d[i],7-pc(po[i]),7-pc(pi[i])});
   budget-=stronger-d[i];d[i]=stronger;
   if(budget<0)return fail(5);
   for(U a=fo[i];a;a&=a-1)extra[__builtin_ctz(a)]|=fo[i]&~(a&-a);
   for(U a=fi[i];a;a&=a-1)extra[__builtin_ctz(a)]|=fi[i]&~(a&-a);
  }
  if(!cover(d,need,budget))return fail(4);
  for(int i=0;i<25;i++){
   for(U a=extra[i];a;a&=a-1)g.blue(i,__builtin_ctz(a));
   if(pc(g.B[i])==10+d[i]+budget){
    for(U a=ALL&~(g.B[i]|b(i));a;a&=a-1)g.red(i,__builtin_ctz(a));
   }
   if(pc(g.R[i])==14){
    for(U a=ALL&~(g.R[i]|b(i));a;a&=a-1)g.blue(i,__builtin_ctz(a));
   }
  }
  U hit[25];
  blockers(g.B,hit);
  for(int i=0;i<25;i++){
   if(hit[i]&g.B[i])return fail(6);
   g.R[i]|=hit[i];
   if(g.R[i]&g.B[i])return fail(1);
  }
  // Blue maximality within p: if even all nonred edges cannot supply the
  // OTHER six edges, this edge must be blue (except the branch units).
  U possible[25];
  for(int i=0;i<25;i++)possible[i]=ALL&~(g.R[i]|b(i));
  blockers(possible,hit);
  for(int i=0;i<25;i++){
   U keep=i==24?below(p):i<p?b(24):0;
   g.B[i]|=ALL&~(b(i)|hit[i]|keep);
   if(g.R[i]&g.B[i])return fail(7);
  }
  if(!memcmp(&g,&old,sizeof(g)))return true;
  if(iter>300)abort();
 }
}
int main(int argc,char**argv){
 p=atoi(argv[1])-1;FILE*f=fopen(argv[2],"w");if(!f)return 2;
 int rank[7][2]={{0,7},{1,7},{1,6},{2,6},{2,5},{3,5},{3,4}};
 Graph base;
 for(int i=0;i<24;i++)for(int j=i+1;j<25;j++){
  bool possible=false;
  for(auto &ab:rank)if(i>=ab[0]&&j-i>=ab[1]-ab[0]&&24-j>=7-ab[1])possible=true;
  if(!possible&&!(j==24&&i<p))base.blue(i,j);
 }
 base.blue(p,24);
 for(int i=0;i<p;i++){base.red(i,24);base.blue(i,p);}
 for(int a=p+1;a<20;a++)for(int b1=a+1;b1<21;b1++)for(int c=b1+1;c<22;c++)
 for(int d=c+1;d<23;d++)for(int e=d+1;e<24;e++){
  int vals[7]={p,a,b1,c,d,e,24};copy(vals,vals+7,cl);
  cm=0;Graph g=base;
  for(int x:cl)cm|=b(x);
  for(int x:cl)g.B[x]|=cm^b(x);
  for(owner=p+1;owner<19;owner++){
   if((cm|base.B[p]|base.B[24])&b(owner))continue;
   tested++;
   Graph h=g;
   for(int x:cl)h.red(owner,x);
   if(close(h)){
    passes++;fprintf(f,"%d %d %d %d %d %d\n",owner+1,a+1,b1+1,c+1,d+1,e+1);
   }
  }
 }
 fclose(f);printf("p=%d tested=%lld survived=%lld first-rejection histogram:",p+1,tested,passes);
 for(int k=0;k<8;k++)printf(" %lld",rejected[k]);puts("");
}
'''
(work/"closure.cc").write_text(src)
cc = shutil.which("c++") or shutil.which("g++")
subprocess.run([cc,"-O3","-std=c++17",str(work/"closure.cc"),"-o",str(work/"closure")],check=True)
print("Artifacts:", work, "source SHA256", hashlib.sha256(src.encode()).hexdigest(), flush=True)
start=monotonic()
for p in (2,1):
    path=work/f"p{p}.table"
    left=270-(monotonic()-start)
    if left<5:break
    try:
        proc=subprocess.run([str(work/"closure"),str(p),str(path)],check=True,timeout=left)
    except subprocess.TimeoutExpired:
        print("p",p,"incomplete; no exhaustive inference",flush=True)
        break
    data=path.read_bytes()
    lines=[tuple(map(int,s.split())) for s in data.splitlines()]
    owners=sorted({q[0] for q in lines})
    print("p",p,"owners still possible:",owners,"distinct cliques",len({q[1:] for q in lines}),
          "table SHA256",hashlib.sha256(data).hexdigest(),
          "elapsed",round(monotonic()-start,1),flush=True)
    (work/f"p{p}.table.gz").write_bytes(gzip.compress(data,mtime=0))
    if len(lines)<=40: print("surviving rows:",lines,flush=True)
```
