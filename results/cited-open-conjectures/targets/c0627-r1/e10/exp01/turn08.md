```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Exact monotone search over V, then over the mandatory light cells of S.
# Once one bonus closes every inherited loss, every completion containing
# that bonus is certified; only the remaining bonus cells can coexist in
# an unresolved assignment. Cache margin lists by the five capacity sums.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdint>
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
 vector<pair<int,short>> ordered;
 for(int k=0;k<(int)ms.size();k++){
  int score=0;bool ok=true;
  for(int j=0;j<5;j++){int n=ms[k].a[j];if(n>a[j]){ok=false;break;}
   score+=abs(sum*n-48*a[j]);}
  if(ok)ordered.emplace_back(score,k);
 }
 sort(ordered.begin(),ordered.end());
 auto &out=cache[key];for(auto p:ordered)out.push_back(p.second);return out;
}
struct Res{bool feasible;I live;};
int H[25],t,v;I U;
W calls,bonus[22],light[22],deep,baseclosed,timeoutAt;
chrono::steady_clock::time_point start;
int budget;bool expired;
double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
Res test(I live){
 calls++;
 if((calls&8191)==0 && elapsed()>budget)expired=true;
 array<int,5>row{},col{};
 for(int i=0;i<25;i++){row[i/5]+=H[i];col[i%5]+=H[i];}
 if(cache.size()>90000)cache.clear();
 const auto &R=ids(row),&C=ids(col);
 if(R.empty()||C.empty())return {false,live};
 int h[5][32]={};
 for(int i=0;i<5;i++)for(int j=1;j<32;j++)
  h[i][j]=h[i][j&(j-1)]+H[5*i+bit(j)];
 bool any=false;
 for(int rr:R){
  const auto&r=ms[rr];int bound[32]={};I kill[32]={};
  for(int j=1;j<32;j++)for(int i=0;i<5;i++){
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
struct Fail{I S,V,loc;}failure;
struct Child{I m;Res r;};
bool lights(I P,I L,I candidates,int need,Res r){
 if(expired)return false;
 light[pc(L)]++;
 if(!r.live)return true;
 if(!need){failure={U|P|L,P,r.live};return false;}
 vector<Child> kids;I bad=0;
 for(I s=candidates;s;s&=s-1){
  int i=bit(s);I m=1u<<i;H[i]++;
  Res z=test(r.live|(r.feasible?0:m));H[i]--;
  if(z.live){kids.push_back({m,z});bad|=m;}
 }
 if(pc(bad)<need)return true;
 for(auto k:kids){
  bad^=k.m;if(pc(bad)<need-1)break;
  int i=bit(k.m);H[i]++;
  bool ok=lights(P,L|k.m,bad,need-1,k.r);H[i]--;
  if(!ok)return false;
 }
 return true;
}
bool visit(I P,I candidates,int need,Res r){
 if(expired)return false;
 bonus[pc(P)]++;
 if(!r.live)return true;
 int slots=19-pc(U|P);
 if(!need){deep++;return lights(P,0,ALL^(U|P),slots,r);}
 if(!slots)candidates&=U;
 vector<Child> kids;I bad=0;
 for(I s=candidates;s;s&=s-1){
  int i=bit(s);I m=1u<<i;int add=(U&m)?2:3;H[i]+=add;
  Res z=test(r.live|(r.feasible?0:m));H[i]-=add;
  if(z.live){kids.push_back({m,z});bad|=m;}
 }
 auto available=[&](I b,int free){return pc(b&U)+min(free,pc(b&~U));};
 if(available(bad,slots)<need)return true;
 for(auto k:kids){
  bad^=k.m;int free=slots-!(k.m&U);
  if(available(bad,slots)<need-1)break;
  if(free<0||available(bad,free)<need-1)continue;
  int i=bit(k.m);int add=(U&k.m)?2:3;H[i]+=add;
  bool ok=visit(P|k.m,bad,need-1,k.r);H[i]-=add;
  if(!ok)return false;
 }
 return true;
}
int main(){
 int T[72][25],a[]={0,1,2,3,4},gi=0;
 do{int b[]={0,1,2,3,4};do{for(int tr:{0,1}){
  for(int i=0;i<25;i++)T[gi][i]=tr?5*b[i%5]+a[i/5]:5*a[i/5]+b[i%5];
  gi++;
 }}while(next_permutation(b+1,b+4));}while(next_permutation(a+1,a+4));
 for(int j=0;j<8;j++)gen(0,48,j,Margin{});
 auto overall=chrono::steady_clock::now();
 for(int tt:{13,12,11}){
  t=tt;v=33-2*t;
  int left=265-int(chrono::duration<double>(chrono::steady_clock::now()-overall).count());
  if(left<3)break;
  budget=min(left,t==13?65:t==12?185:80);
  W closed=0,unclosed=0,reps=0;calls=deep=baseclosed=0;
  fill(bonus,bonus+22,0);fill(light,light+22,0);
  expired=false;start=chrono::steady_clock::now();vector<unsigned char>seen(1u<<25);
  for(I m=(1u<<t)-1;m<=ALL;){
   U=m;I low=m&-m,nxt=m+low;m=nxt|(((nxt^m)/low)>>2);
   if(seen[U])continue;
   if(expired || elapsed()>budget){expired=true;break;}
   int mult=0;for(int j=0;j<72;j++){
    I z=0;for(I s=U;s;s&=s-1)z|=1u<<T[j][bit(s)];
    if(!seen[z]){seen[z]=1;mult++;}
   }
   fill(H,H+25,0);for(I s=U;s;s&=s-1)H[bit(s)]=5;
   Res r=test(U);if(!r.live)baseclosed+=mult;
   bool ok=visit(0,ALL,v,r);
   if(expired)break;
   reps++;
   if(ok)closed+=mult;else{
    if(!unclosed)printf("EVEN MISS t=%d U=%u V=%u S=%u failed losses=%u\n",
                         t,U,failure.V,failure.S,failure.loc);
    unclosed+=mult;
   }
  }
  printf("t=%d complete=%d reps=%llu labeled_U_closed=%llu labeled_U_with_even_miss=%llu core_alone=%llu tests=%llu full_V_visits=%llu seconds=%.1f\n",
         t,!expired,(unsigned long long)reps,(unsigned long long)closed,
         (unsigned long long)unclosed,(unsigned long long)baseclosed,
         (unsigned long long)calls,(unsigned long long)deep,elapsed());
  printf("bonus search nodes by depth:");for(int j=0;j<=v;j++)printf(" %llu",(unsigned long long)bonus[j]);
  printf("\n");fflush(stdout);
 }
}
'''
with TemporaryDirectory() as d:
    p=Path(d)/'bonuses.cpp';e=Path(d)/'bonuses'
    p.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-march=native","-std=c++17",str(p),"-o",str(e)],check=True)
    subprocess.run([str(e)],check=True)
```
