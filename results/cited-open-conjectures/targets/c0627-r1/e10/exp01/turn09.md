```python
from pathlib import Path
from tempfile import TemporaryDirectory
from math import comb
import subprocess, shutil

# Finish the deterministic t=11 orbit list. Then measure the dual
# search at t=10: fix V first and add U, so the baseline already has
# 39 half-units. Both searches test all loss positions simultaneously.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <unordered_map>
#include <vector>
using namespace std;
using I=uint32_t;using W=uint64_t;
const I ALL=(1u<<25)-1;
int pc(I x){return __builtin_popcount(x);}
int bit(I x){return __builtin_ctz(x);}
struct Margin{array<unsigned char,5>a;array<unsigned char,32>s;};
vector<Margin> ms;
void gen(int i,int rem,int t,Margin m){
 if(i==5){if(rem)return;m.s[0]=0;
  for(int j=1;j<32;j++)m.s[j]=m.s[j&(j-1)]+m.a[bit(j)];
  ms.push_back(m);return;}
 const int v[]={-1,1,1,1,-2};
 for(int h=(t*v[i])&7;h<=min(35,rem);h+=8){m.a[i]=h;gen(i+1,rem-h,t,m);}
}
unordered_map<I,vector<short>> cache;
const vector<short>& ids(const array<int,5>& a){
 I key=0;int sum=0;for(int z:a){key=(key<<6)+z;sum+=z;}
 auto it=cache.find(key);if(it!=cache.end())return it->second;
 vector<pair<int,short>> order;
 for(int k=0;k<(int)ms.size();k++){
  int score=0;bool ok=true;
  for(int j=0;j<5;j++){int n=ms[k].a[j];if(n>a[j]){ok=false;break;}
   score+=abs(sum*n-48*a[j]);}
  if(ok)order.emplace_back(score,k);
 }
 sort(order.begin(),order.end());
 auto &out=cache[key];for(auto p:order)out.push_back(p.second);return out;
}
struct Res{bool feasible;I live;};
int H[25],cap;array<int,5>row{},col{};
void change(int i,int a){H[i]+=a;row[i/5]+=a;col[i%5]+=a;cap+=a;}
W calls=0,leaves=0,nodes[30]={};bool expired=false;
chrono::steady_clock::time_point deadline;
Res test(I live){
 if((++calls&16383)==0 && chrono::steady_clock::now()>deadline)expired=true;
 if(cap<48)return {false,live};
 if(cache.size()>160000)cache.clear();
 const auto &R=ids(row);if(R.empty())return {false,live};
 const auto &C=ids(col);if(C.empty())return {false,live};
 int h[5][32]={};
 for(int i=0;i<5;i++)for(int j=1;j<32;j++)
  h[i][j]=h[i][j&(j-1)]+H[5*i+bit(j)];
 bool any=false;
 for(int rr:R){
  const auto&r=ms[rr];int bound[32]={};I kill[32]={};
  for(int i=0;i<5;i++)for(int j=1;j<32;j++){
   bound[j]+=min(h[i][j],int(r.a[i]));
   if(h[i][j]<=r.a[i])kill[j]|=I(j)<<(5*i);
  }
  for(int cc:C){const auto&c=ms[cc];I k=0;bool ok=true;
   for(int j=1;j<32;j++){
    if(c.s[j]>bound[j]){ok=false;break;}
    if(c.s[j]==bound[j])k|=kill[j];
   }
   if(ok){any=true;live&=k;if(!live)return {true,0};}
  }
 }
 return {any,live};
}
I base,fP,fS,fD;int inside,goal;
struct Child{I m;Res r;};
bool visit(I P,I S,I candidates,int need,Res r,bool light){
 if(expired)return false;
 nodes[pc(P)+(light?1:0)]++;
 if(!r.live)return true;
 if(!need){
  if(light){fP=P;fS=S;fD=r.live;return false;}
  leaves++;return visit(P,S,ALL^S,19-pc(S),r,true);
 }
 int slots=19-pc(S);
 if(!slots&&!light)candidates&=base;
 Child kids[25];int n=0;I bad=0;
 for(I s=candidates;s;s&=s-1){
  int i=bit(s);I m=1u<<i;int add=light?1:inside+!(base&m);
  change(i,add);Res z=test(r.live|(r.feasible?0:m));change(i,-add);
  if(z.live){kids[n++]={m,z};bad|=m;}
 }
 auto avail=[&](I b,int free){return light?pc(b):pc(b&base)+min(free,pc(b&~base));};
 if(avail(bad,slots)<need)return true;
 for(int j=0;j<n;j++){
  I m=kids[j].m;bad^=m;
  if(avail(bad,slots)<need-1)break;
  int free=slots-!(S&m);
  if(free<0||avail(bad,free)<need-1)continue;
  int i=bit(m),add=light?1:inside+!(base&m);change(i,add);
  bool ok=visit(light?P:P|m,S|m,bad,need-1,kids[j].r,light);
  change(i,-add);if(!ok)return false;
 }
 return true;
}
int main(){
 int T[72][25],a[]={0,1,2,3,4},gi=0;
 do{int b[]={0,1,2,3,4};do{for(int tr:{0,1}){
  for(int i=0;i<25;i++)T[gi][i]=tr?5*b[i%5]+a[i/5]:5*a[i/5]+b[i%5];gi++;
 }}while(next_permutation(b+1,b+4));}while(next_permutation(a+1,a+4));
 for(int j=0;j<8;j++)gen(0,48,j,Margin{});
 auto start=chrono::steady_clock::now();
 for(int t:{11,10}){
  bool dual=t==10;int bs=dual?13:11,skip=dual?0:39140;
  inside=dual?4:2;goal=dual?10:11;
  calls=leaves=0;expired=false;fill(nodes,nodes+30,0);
  deadline=dual?min(start+chrono::seconds(263),chrono::steady_clock::now()+chrono::seconds(65)):
                start+chrono::seconds(256);
  vector<unsigned char>seen(1u<<25);W skipped=0,closed=0,unc=0;int rep=0,finished=0;
  for(I m=(1u<<bs)-1;m<=ALL;){
   base=m;I low=m&-m,nxt=m+low;m=nxt|(((nxt^m)/low)>>2);
   if(seen[base])continue;
   if(chrono::steady_clock::now()>deadline){expired=true;break;}
   int mult=0;for(int j=0;j<72;j++){
    I z=0;for(I s=base;s;s&=s-1)z|=1u<<T[j][bit(s)];
    if(!seen[z]){seen[z]=1;mult++;}
   }
   if(rep++<skip){skipped+=mult;continue;}
   fill(H,H+25,0);row={};col={};cap=0;
   for(I s=base;s;s&=s-1)change(bit(s),dual?3:5);
   Res r=test(base);bool ok=visit(0,base,ALL,goal,r,false);
   if(expired)break;
   finished++;
   if(ok)closed+=mult;
   else{
    if(!unc)printf("EVEN MISS t=%d U=%u V=%u S=%u losses=%u\n",t,
        dual?fP:base,dual?base:fP,fS,fD);
    unc+=mult;
   }
  }
  printf("RESULT %d %d %d %llu %llu %llu %llu %llu\n",t,!expired,finished,
   (unsigned long long)skipped,(unsigned long long)closed,(unsigned long long)unc,
   (unsigned long long)calls,(unsigned long long)leaves);
  fflush(stdout);
 }
}
'''
with TemporaryDirectory() as d:
    p=Path(d)/'finish.cpp'; e=Path(d)/'finish'
    p.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-march=native","-std=c++17",str(p),"-o",str(e)],check=True)
    out=subprocess.check_output([str(e)],text=True)
    print("RESULT columns: t, exhaustive after skip, completed reps, skipped labels, newly closed labels, labels with miss, margin tests, full-bonus visits")
    print(out,end="")
    for line in out.splitlines():
        if line.startswith("RESULT 11 "):
            t,complete,reps,skipped,closed,miss,calls,leaves=map(int,line.split()[1:])
            assert skipped==2373138
            if complete:
                assert skipped+closed+miss==comb(25,11)
            ways=comb(14,8)*comb(19,11)
            print("combined t=11 certified (S,B)",(skipped+closed)*ways,
                  "of",comb(25,11)*ways)
```
