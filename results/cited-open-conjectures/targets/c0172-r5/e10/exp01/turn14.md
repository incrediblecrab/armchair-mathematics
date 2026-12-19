```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Can a joint conflict persist when the internal seam colors are released
# and only the actual outer boundary is held fixed?
@lru_cache(None)
def disks(P,I):
    if len(P)==2:
        return ((),) if not I else ()
    u,v=P[0],P[-1]
    out=[]
    for h in range(1,len(P)-1):
        f=tuple(sorted((u,v,P[h])))
        for s in range(1<<len(I)):
            L=tuple(x for i,x in enumerate(I) if s>>i&1)
            R=tuple(x for x in I if x not in L)
            for A in disks(P[:h+1],L):
                for B in disks(P[h:],R):
                    out.append(tuple(sorted(A+B+(f,))))
    for x in I:
        for A in disks(P+(x,),tuple(y for y in I if y!=x)):
            if not any(u in f and v in f for f in A):
                out.append(tuple(sorted(A+(tuple(sorted((u,v,x))),))))
    return tuple(out)

def sides(k,j,limit):
    out=[]
    for r in range(1,limit+1):
        b=k+r
        for t in range(limit-r+1):
            n=b+t
            for F in disks(tuple(range(b)),tuple(range(b,n))):
                assert t<2
                E={e for f in F for e in combinations(f,2)}
                ch=sum(1<<h for h,(a,c) in enumerate(combinations(range(k),2))
                       if c>a+1 and (a,c) in E)
                H=[h for h,f in enumerate(F) if j not in f and j+1 not in f]
                for s in range(1<<len(H)):
                    M=tuple(h for i,h in enumerate(H) if s>>i&1)
                    if any(all(v not in F[h] for h in M) for v in range(k,b)):
                        out.append((b,n,F,M,ch))
    return out

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <fstream>
#include <vector>
using namespace std;
using L=long long;
int k,j;
struct Side{int b,n,ch;vector<array<int,3>> f,m;};
int pc(unsigned x){return __builtin_popcount(x);}
struct Disk{
 int n,c[20]={},N[20]={},need[20]={},covered=0,rf=0,insideStat=0,rimStat=0;
 int seamStat[4096]={},rimGaps=0,strongGaps=0,freeGaps=0,fullRim=0;
 vector<int> rim,inside; vector<array<int,3>> marks;
 vector<int> strongTrace,weakTrace;
 void add(const Side& s,int off){
  auto g=[&](int a){return a<k?a:a+off;};
  for(auto f:s.f)for(int a:f)for(int b:f)if(a!=b)N[g(a)]|=1<<g(b);
  for(auto f:s.m){for(int &v:f){v=g(v);covered|=1<<v;}marks.push_back(f);}
 }
 Disk(const Side& a,const Side& b){
  n=a.n+b.n-k;add(a,0);add(b,a.n-k);
  rim.push_back(0);
  for(int i=a.b-1;i>=k;i--)rim.push_back(i);
  rim.push_back(k-1);
  for(int i=k;i<b.b;i++)rim.push_back(i+a.n-k);
  for(int v:rim)rf|=1<<v;
  for(int v=0;v<n;v++){
   if(!(rf>>v&1))inside.push_back(v);
   need[v]=(covered>>v&1)?3:min(3,pc(N[v]));
  }
  for(int v=0;v<k;v++)assert(need[v]==3);
 }
 bool satisfied(int v){
  if(covered>>v&1)return true;
  int m=0;for(int s=N[v];s;s&=s-1)m|=1<<c[__builtin_ctz(s)];
  return pc(m)>=need[v];
 }
 void one(){
  for(auto f:marks)if(c[f[0]]==c[f[1]]||c[f[0]]==c[f[2]]||c[f[1]]==c[f[2]])return;
  for(int v:inside)if(v!=j&&v!=j+1&&!satisfied(v))return;
  int flag=(int)satisfied(j)+2*(int)satisfied(j+1);
  insideStat|=1<<flag;
  for(int v:rim)if(!satisfied(v))return;
  rimStat|=1<<flag;
  int seen[4]={-1,-1,-1,-1},next=0,t=0;
  for(int i=0;i<k;i++){int &a=seen[c[i]];if(a<0)a=next++;t=(t<<2)|a;}
  seamStat[t]|=1<<flag;
 }
 void internal(int i){
  if(i==(int)inside.size()){one();return;}
  for(int a=0;a<4;a++){c[inside[i]]=a;internal(i+1);}
 }
 void outer(int i,int next){
  if(i<(int)rim.size()){
   for(int a=0;a<min(4,next+1);a++){c[rim[i]]=a;outer(i+1,max(next,a+1));}
   return;
  }
  insideStat=rimStat=0;internal(0);
  fullRim+=!!(rimStat&8);
  bool rimGap=(rimStat&6)==6&&!(rimStat&8);
  bool strong=rimGap&&!(insideStat&8);
  bool free=(insideStat&6)==6&&!(insideStat&8);
  rimGaps+=rimGap;strongGaps+=strong;freeGaps+=free;
  if(strong&&strongTrace.empty())for(int v:rim)strongTrace.push_back(c[v]);
  if(rimGap&&weakTrace.empty())for(int v:rim)weakTrace.push_back(c[v]);
 }
};
int main(int argc,char** argv){
 ifstream f(argv[1]);int ns;f>>k>>j>>ns;
 vector<Side>S(ns);
 for(auto &s:S){
  int nf,m;f>>s.b>>s.n>>s.ch>>nf>>m;
  for(int h=0;h<nf;h++){array<int,3>t;for(int &v:t)f>>v;s.f.push_back(t);if(m>>h&1)s.m.push_back(t);}
 }
 L total=0,full=0,sg=0,wg=0,st=0,fr=0,sgwg=0,sgst=0,sgfr=0,wt=0,stt=0;
 int best=-1,ba=0,bb=0,bwin=0;vector<int> br,bt;
 for(int a=0;a<ns;a++)for(int b=0;b<=a;b++){
  if(S[a].ch&S[b].ch)continue;
  int w=1+(a!=b);Disk D(S[a],S[b]);D.outer(0,0);
  bool seam=false;for(int x:D.seamStat)if(!(x&8)&&(x&6)==6)seam=true;
  total+=w;full+=w*(D.fullRim>0);sg+=w*seam;
  wg+=w*(D.rimGaps>0);st+=w*(D.strongGaps>0);fr+=w*(D.freeGaps>0);
  sgwg+=w*(seam&&D.rimGaps);sgst+=w*(seam&&D.strongGaps);sgfr+=w*(seam&&D.freeGaps);
  wt+=w*D.rimGaps;stt+=w*D.strongGaps;
  if(seam&&D.rimGaps){
   int score=10000*!!D.strongGaps+1000*(!S[a].m.empty()&&!S[b].m.empty())-D.fullRim;
   if(best==-1||score>best){best=score;ba=a;bb=b;br=D.rim;
    bt=D.strongGaps?D.strongTrace:D.weakTrace;bwin=D.fullRim;}
  }
 }
 printf("ordered=%lld with-full=%lld seam-gap=%lld rim-gap=%lld strong-rim-gap=%lld "
        "rim-demands-waived-gap=%lld\n",total,full,sg,wg,st,fr);
 printf("also-have-seam-gap: rim-gap=%lld strong-rim-gap=%lld waived-gap=%lld; "
        "rim-gap incidences=%lld strong incidences=%lld\n",sgwg,sgst,sgfr,wt,stt);
 if(!bt.empty()){
  printf("EXAMPLE %d %d winning-rim-traces=%d rim-order",ba,bb,bwin);
  for(int v:br)printf(" %d",v);printf(" fixed-rim-trace ");for(int a:bt)printf("%d",a);printf("\n");
 }
}
'''
with TemporaryDirectory(prefix="exposed_joint_") as tmp:
    w=Path(tmp);(w/"x.cc").write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3",w/"x.cc","-o",w/"x"],check=True)
    for k,j,l in [(4,1,2),(5,1,2),(6,2,1),(6,1,1)]:
        S=sides(k,j,l)
        with (w/"data").open("w") as f:
            print(k,j,len(S),file=f)
            for b,n,F,M,ch in S:
                print(b,n,ch,len(F),sum(1<<h for h in M),*(v for t in F for v in t),file=f)
        text=subprocess.check_output([w/"x",w/"data"],text=True)
        print("k,j,off",k,j,l,text,flush=True)
        for line in text.splitlines():
            if line.startswith("EXAMPLE"):
                _,a,b,*_=line.split()
                print("sides (b,n,F,marks,chords)",S[int(a)],S[int(b)],flush=True)

# Independent unrestricted four-map counts on the ten-vertex near miss.
# The displayed face list already contains the two inserted tips (6,9).
F=((0,1,3),(0,3,6),(3,4,6),(0,4,6),(0,4,5),(1,2,3),
   (0,1,8),(1,2,8),(2,3,8),(3,4,9),(4,8,9),(3,8,9),(4,7,8))
N=[{w for f in F if v in f for w in f if v!=w} for v in range(10)]
total=Counter();gap=[];good=[]
for p in product(range(4),repeat=5):
    if p[0] or any(p[i]>1+max(p[:i]) for i in range(1,5)):continue
    D=Counter()
    for q in product(range(4),repeat=5):
        c=p+q
        ok=[len({c[w] for w in n})>=min(3,len(n)) for n in N]
        if all(ok[v] for v in (0,3,4,5,6,7,8,9)):
            D[int(ok[1])+2*int(ok[2])]+=1
    mult=(1,4,12,24,24)[len(set(p))]
    for f,n in D.items():total[f]+=mult*n
    name=''.join(map(str,p))
    if D[3]:good.append((name,D[3]))
    elif D[1] and D[2]:gap.append((name,tuple(D[i] for i in range(4))))
print("ten-vertex example, number of named full maps:",total[3],
      "winning canonical traces with raw map count per named trace:",good,
      "gap traces with counts [neither,only 1,only 2,both]:",gap,flush=True)
```
