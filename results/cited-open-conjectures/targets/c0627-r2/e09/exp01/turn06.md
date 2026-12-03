```python
import base64, json, shutil, subprocess, tempfile, zlib
from pathlib import Path
from collections import Counter

payload=r"""c-pO3ZIa_U2)q!lN}%tvq~`wD*lr{{nXDzdw%!ldWD*)0XpsDRy@CW$iPFWYB$cMptEd*STz=%mUrmx^X`)fIiWP}nQjlblRVu#^KQMg_PYJ#hACntL`fci-jGwI$p5ZaW4B!Csh|dwfF)UHmJ{(?BJ06(*r*5pb#`V*9LG)MJV0Cb|F45l1;V*Y7<(&dOu|O7PI>l4c#0Vd$DSVlpDQ<~;C&=_*h2O!2<&RSJoAl^abRW&6MQQk=NFzy*Ertg~3&Jsh0+JQb-XBD{V#I8!WDnTkxHH4{i&Jz~MPM^?RhE|Z0t-~DFm;p+v|~H;rHr0{O&__WBOUl^Osdl%JO;Q7@EPDVz-yqs*r58=B-k-FgEKnAGrsYGEvTzelWZhxBYDC$rbW(btY#Ji=l?b7lqD5`cv6!D<ps`LW<x%iR3c~TnFE`o|H6dgfWP3$nF|pr$Q<}JlP9%xws8s_e6cdTYzPS-b2jnxx3c0;VfZwMKg3>`kF@L{o_`Hd{XP6{?G3~nuyXL;5z5Lldr!6M4Zt@?Jl16CdphfRyR!B&VhtVS+YOfwd&NJTe~TNydZh2|zs6w!a9OdUD2+))%IPEJzm2PpMR)spZ;Zu8D%}Qm%(3x&xdc=W;8$nEj(eTkm8JKIL-Ru00~RB?1dJs>%v?>GRgTLPV81lJ1kl>Xsmo+pwv{5%TmPf1zAun;Tug7eSM-<l?Am#5d(-Thy&6w6d>8u$FiM&Rfc)VB>uC#!2OR<m7h~E3+<k8op!X3PrSFuQtMx92X$|rUF}eE~uMv4F&s)~R6b6h#-2$-dx!=1~gzL+$<x@uE)Ggyyf%92gyN2}lYR*2%`v`sBg^<A@RN52s+{fsH1a~ktu%$KR+(SdzHk-Wa+XX_$ENI&y{0^DMLB`7oTfL8QsvCc_*$5DCf`C)0C+Z2U4}rS`(^}+xrokX>-pCk3Yk3Ip%W<6-;Uxld4<*eI&G)g^wgZ&o#{WR&2cnKT(Ru5`-0~iB5yA8x!sW>q0Zv99(UuUb98_ygIfcTTdEGT6`D@5H5dH4Ujx>9UU`J>j+hatV%l{5hPfF*$-SuS3oy#P)x9qoJ-g-ZDc)VimAjjC6%^A7H)U#G4%v91H2Fof8YGvrxuhnq_Id4IJZ*Irj?}~PA&>^k*BuYKcKy-;XLyxX8KYsw>BxVN"""
rows=[rep if x<0 else rep+[512+x]
      for rep,xs in json.loads(zlib.decompress(base64.b85decode(payload))) for x in xs]
assert len(rows)==289 and all(len(r)==12 for r in rows)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int pw[]={1,3,9,27,81,243,729},dig[729][6],wt[729],opp[729];
unsigned char plus3[243][243],minus3[243][243];
signed char plen[243][243];
vector<int> sub[729];
int pt[12],mx[12],m[12];
int red(int x){return (x%3+3)%3;}
void init(){
 for(int i=0;i<729;i++)for(int j=0;j<6;j++){
  int x=dig[i][j]=(i/pw[j])%3;wt[i]+=x;opp[i]+=red(-x)*pw[j];
 }
 for(int i=0;i<729;i++)for(int j=0;j<729;j++){
  bool fits=true;for(int k=0;k<6;k++)fits&=dig[j][k]<=dig[i][k];
  if(fits)sub[i].push_back(j);
  if(i<243&&j<243){
   plen[i][j]=fits?wt[j]:-64;
   for(int k=0;k<5;k++)plus3[i][j]+=pw[k]*red(dig[i][k]+dig[j][k]);
  }
 }
 for(int i=0;i<243;i++)for(int j=0;j<243;j++)minus3[i][j]=plus3[i][opp[j]];
 for(int i=0;i<729;i++)stable_sort(sub[i].begin(),sub[i].end(),[i](int a,int b){
  return abs(2*wt[a]-wt[i]-2)<abs(2*wt[b]-wt[i]-2);
 });
}
struct Anchor{
 int a,P[5],Q[6],F[5][6],val[729],res[729],carry[729],base[729],hot;
 vector<int> dirs;
 void setup(int anchor){
  a=anchor;hot=-1;dirs.clear();
  int echelon[5][5]={},p=0,q=0;
  for(int i=0;i<12;i++)if(i!=a){
   int v[5];for(int j=0;j<5;j++)v[j]=red(dig[pt[i]][j]-dig[pt[a]][j]);
   bool indep=false;
   for(int j=0;j<5;j++)if(v[j]){
    if(echelon[j][j]){
     int b=v[j];for(int k=j;k<5;k++)v[k]=red(v[k]-b*echelon[j][k]);
    }else{
     int b=v[j];for(int k=j;k<5;k++)echelon[j][k]=red(b*v[k]);
     P[p++]=i;indep=true;break;
    }
   }
   if(!indep){assert(q<6);Q[q++]=i;}
  }
  assert(p==5&&q==6);
  int M[5][11];
  for(int i=0;i<5;i++)for(int j=0;j<11;j++)
   M[i][j]=red(dig[pt[j<5?P[j]:Q[j-5]]][i]-dig[pt[a]][i]);
  for(int j=0;j<5;j++){
   int h=j;while(h<5&&!M[h][j])h++;assert(h<5);
   for(int k=0;k<11;k++)swap(M[j][k],M[h][k]);
   int t=M[j][j];for(int k=j;k<11;k++)M[j][k]=red(M[j][k]*t);
   for(int i=0;i<5;i++)if(i!=j){
    t=M[i][j];for(int k=j;k<11;k++)M[i][k]=red(M[i][k]-t*M[j][k]);
   }
  }
  for(int i=0;i<5;i++)for(int j=0;j<6;j++)F[i][j]=M[i][5+j];
  for(int u=0;u<729;u++){
   val[u]=res[u]=carry[u]=0;
   for(int i=0;i<5;i++){
    int t=0;for(int j=0;j<6;j++)t+=F[i][j]*dig[u][j];
    int v=red(-t);val[u]+=red(t)*pw[i];res[u]+=v*pw[i];carry[u]+=red((t+v)/3)*pw[i];
   }
   base[u]=wt[u]+wt[res[u]];
   if(u<opp[u])dirs.push_back(u);
  }
  assert(dirs.size()==364);
  stable_sort(dirs.begin(),dirs.end(),[&](int u,int v){
   return min(base[u],base[opp[u]])<min(base[v],base[opp[v]]);
  });
 }
 // Test the other eleven points. The actual free columns in the lifted
 // pivot basis are F+3H. The unknown shift H*u has 243 possibilities.
 void cover(int u,bool minus,int *miss,int &n){
  int hf=0,hp=0;
  for(int j=0;j<6;j++){
   int b=m[Q[j]]-dig[u][j];if(b<0)return;hf+=pw[j]*(b/3);
  }
  for(int j=0;j<5;j++){
   int b=m[P[j]]-dig[res[u]][j];if(b<0)return;hp+=pw[j]*(b/3);
  }
  const int lo=(37-base[u]+2)/3,hi=(45-base[u])/3;
  auto lengths=plen[hp];
  for(int y:sub[hf]){
   int l=wt[y];if(l>hi||l+wt[hp]<lo)continue;
   int t=opp[plus3[carry[u]][val[y]]];
   auto table=minus?plus3[t]:minus3[t];
   for(int k=n-1;k>=0;k--){
    int s=l+lengths[table[miss[k]]];
    if(lo<=s&&s<=hi)miss[k]=miss[--n];
   }
   if(!n)return;
  }
 }
 bool universal(int u){
  int miss[243],n=243;iota(miss,miss+n,0);
  cover(u,false,miss,n);if(n)cover(opp[u],true,miss,n);return !n;
 }
 int solve(){
  int t=0;
  if(hot>=0){++t;if(universal(hot))return t;}
  for(int u:dirs)if(u!=hot){
   ++t;if(universal(u)){hot=u;return t;}
  }
  return 0;
 }
} charts[12];
int id,tot,fail,maxtries,exampleM[12],exA,exU;
long long trials;
void exact(int i,int rem){
 if(i<12){
  for(int d=0;d<=min({2,rem,mx[i]-1});d++){m[i]=mx[i]-d;exact(i+1,rem-d);}
  return;
 }
 if(rem)return;
 ++tot;int a=find(m,m+12,8)-m;assert(a<12);
 int t=charts[a].solve();
 if(!t){
  ++fail;cout<<"F "<<id;for(int b:m)cout<<" "<<b;cout<<"\n";
 }else{
  trials+=t;if(t>maxtries){
   maxtries=t;copy(m,m+12,exampleM);exA=a;exU=charts[a].hot;
  }
 }
}
int main(){
 init();
 auto start=chrono::steady_clock::now();
 while(cin>>id){
  for(int i=0,t;i<12;i++){cin>>t;pt[i]=t%256;mx[i]=8-3*(t/256);}
  for(int i=0;i<12;i++)if(mx[i]==8)charts[i].setup(i);
  tot=fail=maxtries=0;trials=0;
  exact(0,accumulate(mx,mx+12,0)-85);
  cout<<"R "<<id<<" "<<tot<<" "<<fail<<" "<<trials<<" "<<maxtries<<" "<<exA<<" "<<exU;
  for(int b:exampleM)cout<<" "<<b;cout<<"\n";
  if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>240)break;
 }
}
'''
with tempfile.TemporaryDirectory(prefix="egz12-") as tmp:
    p=Path(tmp);(p/"a.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "c++","-O3","-std=c++17",str(p/"a.cpp"),"-o",str(p/"a")],check=True)
    data="".join(" ".join(map(str,[i,*row]))+"\n" for i,row in enumerate(rows))
    run=subprocess.run([p/"a"],input=data,text=True,capture_output=True,check=True)
R=[];fail=[]
for line in run.stdout.splitlines():
    k,*s=line.split()
    (R if k=="R" else fail).append(list(map(int,s)))
def kind(i): return tuple(sorted(2-x//256 for x in rows[i])[:3])
print("rows completed",len(R),"of",len(rows),"last",R[-1][0])
for c in sorted({kind(r[0]) for r in R}):
    rr=[r for r in R if kind(r[0])==c]
    worst=max(rr,key=lambda r:r[4])
    print("caps",c,"rows",len(rr),"exact",sum(r[1] for r in rr),"unresolved",sum(r[2] for r in rr),
          "signed directions tried on successes",sum(r[3] for r in rr),
          "hardest [row, attempts, anchor, direction, multiplicities]",[worst[0],*worst[4:]])
print("unresolved by row",dict(Counter(r[0] for r in fail)),"examples",fail[:4])
if 0<len(fail)<=2000:
    print("unresolved payload",base64.b85encode(zlib.compress(json.dumps(fail,separators=(",",":")).encode(),9)).decode())
```
