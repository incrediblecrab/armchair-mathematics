```python
from itertools import product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which

# Exhaust the maximal blue-secant case, over the whole realization space.
# For an off-p line with m blue points and one red anchor at infinity,
# every exterior blue needs m distinct witnesses for the marked slopes,
# chosen from seven finite reds and p. Its unsafety requires at least one
# further finite red (the second red might be the anchor). Thus m<=7.
# At equality the unused red and the anchor must be on its horizontal.
# Precisely six of the other directions are witnessed by distinct reds,
# the seventh by p. On a p-line with m infinity blues the bound is m<=6:
# all m witnesses are red, and two further reds must witness unsafety.
for m in range(7,12):
    print("infinity blues",m,"exterior blues",11-m,
          "off-p excess witnesses",m+1-8,"p-line excess",m+2-8)
# If there is no exterior blue, at most one red can be unsafe.

# For m=7 off p: four exterior blues, each with exactly one horizontal
# red. These are four separate rows. Every remaining finite red must
# share its horizontal with p, since its line to the red anchor needs
# an owner. Hence the fifth row contains p and three reds.
# Every blue/red pair in different rows, and every blue/p pair, crosses
# at a marked slope. A blue/blue pair must also cross at a marked slope,
# since it needs a red or p on its line. Any unmarked crossing therefore
# contains p and only reds. At each marked slope every exterior blue must
# cross, and at least one reds-only block must witness the infinity blue.
src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
struct Move { int end; U change; int blue, rr; };
int row[12],clr[12],bb[12];
U goal;
unordered_set<U> seen;
long long visits=0, dead[8]={};
vector<U> path;
int digit(U u,int i){return (u>>(4*i))&15;}
U flip(U u,int i,int j){
 U r=0;
 for(;i<j;i++,j--){U d=digit(u,i)^digit(u,j);r|=(d<<(4*i))|(d<<(4*j));}
 return r;
}
bool dfs(U ord,int marked){
 if(ord==goal)return marked==7;
 if(!seen.insert(ord|(U(marked)<<48)).second)return false;
 visits++;dead[marked]++;
 vector<Move> ma[12],un;
 for(int i=0;i<11;i++){
   int b=0,r=0,p=0,mask=0;
   for(int j=i;j<12;j++){
     int id=digit(ord,j);
     if(j>i && row[id]<=row[digit(ord,j-1)])break;
     if(clr[id]==1){b++;mask|=bb[id];}else if(clr[id]==2)p++;else r++;
     if(j==i)continue;
     U f=flip(ord,i,j);
     if(p&&!b&&r)un.push_back({j+1,f,0,0});
     // In each marked direction there is already one blue at infinity.
     // Ties involving p have no red; otherwise either one red witnesses
     // finite blues, or a block of at least two reds meets the infinity blue.
     if((p&&!r&&b)||(!p&&r==1&&b)||(!p&&!b&&r>=2))
        ma[i].push_back({j+1,f,mask,int(!p&&!b&&r>=2)});
   }
 }
 if(marked<7){
   auto choose=[&](auto&&self,int i,U f,int b,bool rr)->bool{
     if(i>=11){
       if(b!=15||!rr)return false;
       path.push_back((U(marked+1)<<48)|(ord^f));
       if(dfs(ord^f,marked+1))return true;
       path.pop_back();return false;
     }
     if(self(self,i+1,f,b,rr))return true;
     for(auto mv:ma[i])
       if(self(self,mv.end,f^mv.change,b|mv.blue,rr||mv.rr))return true;
     return false;
   };
   if(choose(choose,0,0,0,false))return true;
 }
 for(auto mv:un){
   path.push_back((U(marked)<<48)|(ord^mv.change));
   if(dfs(ord^mv.change,marked))return true;
   path.pop_back();
 }
 return false;
}
int main(){
 int patterns=0,count=0,closed=0;
 for(int pr=0;pr<5;pr++)for(int pp=0;pp<4;pp++)for(int mask=0;mask<16;mask++){
   array<int,5> a,rev,hor,both;
   for(int q=0,k=0;q<5;q++)a[q]=(q==pr)?4+pp:(mask>>k++&1);
   for(int q=0;q<5;q++)hor[q]=q==pr?11-a[q]:1-a[q];
   for(int q=0;q<5;q++){rev[q]=a[4-q];both[q]=hor[4-q];}
   patterns++;
   if(a>min(rev,min(hor,both)))continue;
   count++;
   int id=0,bc=0;U initial=0;goal=0;
   for(int q=0;q<5;q++){
     for(int ix=0;ix<(q==pr?4:2);ix++,id++){
       row[id]=q;clr[id]=(q==pr)?(ix==pp?2:0):(ix==a[q]?1:0);
       bb[id]=clr[id]==1?(1<<bc++):0;
       initial|=U(id)<<(4*id);
     }
   }
   int pos=0;
   for(int q=4;q>=0;q--)for(int i=0;i<12;i++)
      if(q==row[i])goal|=U(i)<<(4*pos++);
   seen.clear();path.clear();
   if(dfs(initial,0)){
     printf("ALLOWABLE row code");for(int x:a)printf(" %d",x);
     printf("; sweep (marked count and nibble-packed order):");
     for(U x:path)printf(" %llx",(unsigned long long)x);
     printf("\n");return 0;
   }
   closed++;
 }
 printf("initial patterns %d reflection orbits %d excluded %d visits %lld\n",patterns,count,closed,visits);
 printf("reachable states by number of marked sweeps:");for(auto d:dead)printf(" %lld",d);printf("\n");
}
'''
with TemporaryDirectory() as d:
    f=Path(d)/"seven.cpp";e=Path(d)/"seven"
    f.write_text(src)
    run([which("c++") or "g++","-std=c++17","-O3",str(f),"-o",str(e)],check=True)
    run([str(e)],check=True)

# Independently count the initial-order orbits represented by the sweep.
orbits=Counter()
for pr,pp,mask in product(range(5),range(4),range(16)):
    it=iter((mask>>i)&1 for i in range(4))
    a=tuple(4+pp if i==pr else next(it) for i in range(5))
    h=tuple(11-v if v>=4 else 1-v for v in a)
    orbits[min(a,h,a[::-1],h[::-1])]+=1
print("independent reflection-orbit multiplicities",sorted(Counter(orbits.values()).items()))
```
