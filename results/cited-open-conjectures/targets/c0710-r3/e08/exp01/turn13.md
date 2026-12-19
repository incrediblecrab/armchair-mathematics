```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd,isqrt
import base64,zlib,subprocess

# Measure whole-class exclusions, rather than counting just two seed unions.
blob='c-jTQ0k)zb006*;h=7DbNJM04N@iAkD!1-`vYi1L1TY6V0;m852804y0$zby03pFvfkp$p1A7bX0UR9YdT<`VFoH3FZ~@C5JR?Xi@Op#qFM}w<G-EvDbymwvs!W^A*v$9YG-vaYJz^G9mfkSO5D|z=NEl=l6bi})svT?$JbLKQ@G`@DgwF)y3#JeJd~-x|%yP<e<8tToValf^f22IE`TL6sh6qK3BPP&BBEChHLTZon0l5zO5p@BbCp69|+|cre?g_<D!DJy#p=@E=!urC8BCeR!m<qg6m^Zi<SRHWV@UF$S!>5491&2GnM!dZ6bH#sOLM7pv)P_h)bW4mUwkK{NZ6JOk{Y-|1Op!cRS}MvKs*bd2sp;t6(!)U83+-llP4xMt@mDfka#KoIx=@B#PKoh76OQSQnKRoD%w5<pvN5ttV%Imjt!(+X;dWz&%@8*sZI&;u9IuaDv|OIJ>bO30GxGMvPYdrJ{4Z5?TS;HJx$=)%_<9%W!(6xbdj1JD2yKN9!c4->!bcHS*#xOCayLnPlkP5$4|$5ROR|5-ah2iU*34VGY}=@sN$IO{Pjy~Z_%;6B^sBZ{eTce!Y5y_y&$yR4t)}~${<pVj|47z->~XdJ=Z;_3{#-Zo*YqC}2|dF'
raw=zlib.decompress(base64.b85decode(blob))
prim=[tuple(raw[j:j+3]) for j in range(0,len(raw),3)]
cuts={tuple(d*x for x in z) for z in prim for d in range(1,56//z[-1]+1)}
assert len(cuts)==419
@lru_cache(None)
def sp(n):return next(d for d in range(isqrt(n),0,-1) if n%(d*d)==0)
ids={};records=[]
for i,j,k in combinations(range(1,57),3):
    a,b=k*(j-i),j*(k-i);d2=sp(gcd(a,b))**2;uv=(a//d2,b//d2)
    records.append((i,j,k,ids.setdefault(uv,len(ids))))
keys=list(ids)
old=[(0,2,9,10,27,34),(0,3,5,27,30,35),(0,10,15,18,25,42),
     (0,16,17,18,25,50),(0,18,25,26,27,50),(0,1,11,13,30,45),(0,2,11,15,24,26)]
oldm={sum(1<<(a+d*x) for x in J) for I in old for J in (I,tuple(I[-1]-x for x in I))
      for d in range(1,56//I[-1]+1) for a in range(57-d*I[-1])}
cpp=r'''
#include<cstdio>
#include<cstdint>
#include<vector>
#include<algorithm>
using M=uint64_t;
struct Row{std::vector<int> dup; int wt;};
std::vector<Row> remaining;
std::vector<M> old;
M ban[57][57][57],mask;
int model[57][57][57],sel[13],special[3],gcount,stamp[30000],used[30000],tick;
long long tables[2][8][2];
void tally(){
 ++tick;int f=0;Row r;r.wt=57-sel[12];
 for(int a=0;a<10;a++){int h=sel[a];
 for(int b=a+1;b<11;b++)for(int c=b+1;c<12;c++)for(int d=c+1;d<13;d++){
    int g=model[sel[b]-h][sel[c]-h][sel[d]-h];
    if(stamp[g]==tick && used[g]!=tick){
       used[g]=tick;r.dup.push_back(g);
       for(int j=0;j<3;j++)if(g==special[j])f|=1<<j;
    }
    stamp[g]=tick;
 }}
 int o=0;for(M x:old)if((x&mask)==x){o=1;break;}
 ++tables[o][f][0];tables[o][f][1]+=r.wt;
 if(!o&&!f)remaining.push_back(std::move(r));
}
void dfs(int d,M cand){
 int need=13-d,cnt=__builtin_popcountll(cand);
 while(cnt>=need){
  M b=cand&-cand;int n=__builtin_ctzll(b);cand^=b;--cnt;
  sel[d]=n;
  if(need==1){mask^=b;tally();mask^=b;continue;}
  M c=cand;
  for(int j=1;j<d&&c;j++)for(int i=0;i<j;i++)c&=~ban[sel[i]][sel[j]][n];
  if(__builtin_popcountll(c)>=need-1){mask^=b;dfs(d+1,c);mask^=b;}
 }
}
int main(){
 int nc,nr,no;if(scanf("%d%d%d%d%d%d%d",&nc,&nr,&no,&gcount,special,special+1,special+2)!=7)return 1;
 for(int i,j,k;nc--;){if(scanf("%d%d%d",&i,&j,&k)!=3)return 1;
  for(int a=0;a+k<57;a++)ban[a][a+i][a+j]|=M(1)<<(a+k);}
 for(int i,j,k,g;nr--;){if(scanf("%d%d%d%d",&i,&j,&k,&g)!=4)return 1;model[i][j][k]=g;}
 for(unsigned long long x;no--;){if(scanf("%llu",&x)!=1)return 1;old.push_back(x);}
 mask=1;sel[0]=0;dfs(1,(M(1)<<57)-2);
 for(int o=0;o<2;o++)for(int f=0;f<8;f++)printf("T %d %d %lld %lld\n",o,f,tables[o][f][0],tables[o][f][1]);
 long long empty=0,ew=0;
 for(auto&r:remaining)if(r.dup.empty()){empty++;ew+=r.wt;}
 printf("NO_REPEAT %lld %lld\n",empty,ew);
 for(int j=0;j<35 && !remaining.empty();j++){
    std::vector<int> cs(gcount),ws(gcount);
    for(auto&r:remaining)for(int g:r.dup){++cs[g];ws[g]+=r.wt;}
    int g=std::max_element(cs.begin(),cs.end())-cs.begin();
    if(!cs[g])break;
    printf("G %d %d %d %zu\n",g,cs[g],ws[g],remaining.size()-cs[g]);
    remaining.erase(std::remove_if(remaining.begin(),remaining.end(),[g](const Row&r){
       return std::find(r.dup.begin(),r.dup.end(),g)!=r.dup.end();
    }),remaining.end());
 }
}
'''
open("m.cpp","w").write(cpp)
subprocess.run(["g++","-O3","-mpopcnt","-std=c++17","m.cpp","-o","m"],check=True)
models=[(4,6),(66,69),(12,15)]
data="%d %d %d %d %d %d %d\n"%(len(cuts),len(records),len(oldm),len(ids),*(ids[x] for x in models))
data+="".join("%d %d %d\n"%c for c in cuts)+"".join("%d %d %d %d\n"%c for c in records)
data+="".join(f"{m}\n" for m in oldm)
out=subprocess.run(["./m"],input=data,text=True,capture_output=True,check=True)
rows=[];greedy=[]
for line in out.stdout.splitlines():
    tag,*z=line.split();z=list(map(int,z))
    if tag=="T":rows.append(z)
    elif tag=="G":greedy.append((keys[z[0]],*z[1:]))
    else:print(tag,z)
for lab,rr in [("419 four-shape filters",rows),("also seven named filters",[r for r in rows if not r[0]])]:
    for mask,label in [(0,"cohort"),(1,"(4,6)"),(2,"(66,69)"),(4,"(12,15)"),(7,"union")]:
        print(lab,label,"(anchored, all placements)",
              tuple(sum(r[j] for r in rr if not mask or r[1]&mask) for j in (2,3)))
print("Prospective greedy coverage after the certified three classes and named filters;",
      "(u,v), anchored support, placement support, remaining IF all further cuts succeed:")
print(greedy)
```
