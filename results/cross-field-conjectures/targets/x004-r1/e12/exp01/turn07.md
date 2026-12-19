```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# The same 40 absolute cut-word shards as turn 6, in the same order.
# This is a finite permutation presolve, not another batch of SAT calls.
s2="0110111111 0111011111 0111101111".split()
s4=("0010101111 0010110111 0010111011 0010111101 0011001111 "
    "0011010111 0011011011 0011011101 0011100111 0011101011 "
    "0011101101 0011110101 0101010111 0101011011 0101101011").split()
w2="""22 23023230
11 62486284
11 21646412
11 63416431
11 32426436
00 86424826
00 24545425
22 35256236
00 24672746
11 56361531
00 24572574
11 16433614
11 63461431
11 25447257
00 65315361
22 10130103
22 53173571
11 16242461
11 73531571
22 34161436"""
w4="""1331 042402
4224 212121
1221 153135
1001 202303
2112 452542
1001 310301
1313 141224
4242 646242
4224 642462
0110 135153
3131 342423
1331 315315
4224 132231
2112 143134
3322 264264
2424 323232
4224 123413
1313 110220
1331 131030
4224 042402"""
cases=[]
for n,sch,ww in [(2,s2,w2),(4,s4,w4)]:
    for h,line in enumerate(ww.splitlines()):
        s=sch[h%len(sch)]
        a,b=line.split()
        cases.extend([f"{n} {h} 0 {s} {a} {b}",
                      f"{n} {h} 1 {''.join(str(1-int(i)) for i in s)} {b} {a}"])

cpp=r'''
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using P=array<int,12>;
using W=long long;
constexpr int M=12,F=4095;
P p[11],q[11],pos[10],mapping;
int pre[10][13],available[10][13],s[10],cut[10],x[10],y[10],ready[10],res[10];
W factorial[13],cnt[5],nodes;
int ntag,htag,revtag;
struct Pair{int t,u;vector<pair<int,int>> inv;int bad[12]{};};
vector<Pair> pairs;

void prepare(string sched,string a,string b){
 iota(p[0].begin(),p[0].end(),0);q[0]=p[0];int z[2]={};
 for(int t=0;t<10;t++){
  int i=s[t]=sched[t]-'0',k=cut[t]=(i?b:a)[z[i]++]-'0';
  p[t+1]=p[t];q[t+1]=q[t];P &r=i?q[t+1]:p[t+1];
  x[t]=r[k];y[t]=r[k+1];swap(r[k],r[k+1]);
  pre[t][0]=0;
  for(int j=0;j<M;j++){
   pos[t][p[t][j]]=j;pre[t][j+1]=pre[t][j]|(1<<p[t][j]);
  }
  for(int d=0;d<=M;d++){
   int j=0;while(j<M&&q[t][j]<d)j++;available[t][d]=j;
  }
  ready[t]=1+*max_element(q[t].begin(),q[t].begin()+min(M,k+2));
 }
 assert(p[0]==p[10]&&q[0]==q[10]);
 pairs.clear();
 for(int t=0;t<10;t++)for(int u=t+1;u<10;u++)
 if(s[t]==s[u]&&x[t]==y[u]&&y[t]==x[u]){
  Pair e{};e.t=t;e.u=u;
  for(int j=0;j<M;j++)for(int k=0;k<j;k++){
   if((find(p[t].begin(),p[t].end(),j)<find(p[t].begin(),p[t].end(),k))
     !=(find(p[u+1].begin(),p[u+1].end(),j)<find(p[u+1].begin(),p[u+1].end(),k)))e.bad[j]|=1<<k;
   if((find(q[t].begin(),q[t].end(),j)<find(q[t].begin(),q[t].end(),k))
     !=(find(q[u+1].begin(),q[u+1].end(),j)<find(q[u+1].begin(),q[u+1].end(),k)))e.inv.emplace_back(j,k);
  }
  pairs.push_back(e);
 }
}

// Exact local test: the union of the two above-pair prefixes must be
// exhausted before either agent takes a pair endpoint. Otherwise there
// is no divergence, or the opponent takes a common higher item just
// after divergence and the mover recovers both endpoints in both games.
bool edge(int t,int k1,int k2){
 int seen=0,m=pre[t][k1];
 for(int j=0;j<k2;j++)m|=1<<mapping[q[t][j]];
 int z=popcount((unsigned)m);
 if(z%2!=s[t])return false;
 int j=0,k=0;
 for(int h=0;h<z;h++){
  if(h%2==0){
   while(j<k1&&(seen>>p[t][j]&1))j++;
   if(j==k1)return false;
   seen|=1<<p[t][j++];
  }else{
   while(k<k2&&(seen>>mapping[q[t][k]]&1))k++;
   if(k==k2)return false;
   seen|=1<<mapping[q[t][k++]];
  }
 }
 assert(seen==m);res[t]=F^m;return true;
}
bool opposite(const Pair&e,int d,int used){
 int R=res[e.t];if(R!=res[e.u])return false;
 for(int j=0;j<M;j++)if((R>>j&1)&&(e.bad[j]&R))return false;
 int n=popcount((unsigned)(R&~used));
 for(auto [j,k]:e.inv){
  if(j<d && !(R>>mapping[j]&1))continue;
  if(k<d && !(R>>mapping[k]&1))continue;
  if(n >= (j>=d)+(k>=d))return false;
 }
 return true;
}
int rr(int t){
 int seen=0,own=0,j=0,k=0;
 for(int h=0;h<12;h++){
  if(h%2==0){
   while(seen>>p[t][j]&1)j++;
   int b=1<<p[t][j++];seen|=b;own|=b;
  }else{while(seen>>mapping[q[t][k]]&1)k++;seen|=1<<mapping[q[t][k++]];}
 }return own;
}
void dfs(int d,int used,int ok){
 ++nodes;
 for(int t=0;t<10;t++)if(!(ok>>t&1)){
  int k1,k2;
  if(s[t]){
   if(d<ready[t])continue;
   k2=cut[t];k1=min(pos[t][mapping[x[t]]],pos[t][mapping[y[t]]]);
  }else{
   int L=available[t][d];
   if(!d||L==available[t][d-1])continue;
   k1=cut[t];k2=0;
   while(k2<L&&mapping[q[t][k2]]!=x[t]&&mapping[q[t][k2]]!=y[t])k2++;
   if(k2==L)continue;
  }
  if(!edge(t,k1,k2)){cnt[0]+=factorial[12-d];return;}
  ok|=1<<t;
 }
 for(auto &e:pairs)if((ok>>e.t&1)&&(ok>>e.u&1)&&opposite(e,d,used)){
  cnt[1]+=factorial[12-d];return;
 }
 if(d<12){
  for(int u=F^used;u;u&=u-1){int bit=u&-u;mapping[d]=countr_zero((unsigned)bit);dfs(d+1,used|bit,ok);}
  return;
 }
 assert(ok==1023);int A[11];for(int t=0;t<10;t++)A[t]=rr(t);A[10]=A[0];
 for(int t=0;t<10;t++){
  assert(A[t]!=A[t+1]);
  for(int u=t+1;u<10;u++)if(s[t]==s[u]&&
    (A[t]&~A[t+1])==(A[u+1]&~A[u])&&(A[t+1]&~A[t])==(A[u]&~A[u+1])){cnt[2]++;return;}
 }
 // A zero sum of a nonempty subset of this mover's signed changes
 // is another integer infeasibility certificate for strict improvement.
 for(int i=0;i<2;i++){
  int tm=0;for(int t=0;t<10;t++)if(s[t]==i)tm|=1<<t;
  for(int m=tm;m;m=(m-1)&tm){
   int v[12]={};
   for(int z=m;z;z&=z-1){int t=countr_zero((unsigned)z);
    for(int j=0;j<12;j++)v[j]+=((A[t+1]>>j)&1)-((A[t]>>j)&1);}
   if(all_of(v,v+12,[](int a){return a==0;})){cnt[3]++;return;}
  }
 }
 if(!cnt[4]){
  cout<<"NEEDS UTILITIES "<<ntag<<":"<<htag<<":"<<revtag<<" q";for(int a:mapping)cout<<" "<<a;
  cout<<" ownership";for(int t=0;t<10;t++)cout<<" "<<A[t];cout<<endl;
 }
 cnt[4]++;
}
int main(){
 factorial[0]=1;for(int j=1;j<=12;j++)factorial[j]=j*factorial[j-1];
 string z,a,b;array<W,5> total[2][2]{};
 while(cin>>ntag>>htag>>revtag>>z>>a>>b){
  prepare(z,a,b);fill(cnt,cnt+5,0);nodes=0;dfs(0,0,0);
  assert(accumulate(cnt,cnt+5,0LL)==factorial[12]);
  auto &T=total[ntag==4][revtag];for(int k=0;k<5;k++)T[k]+=cnt[k];
  cout<<ntag<<":"<<htag<<":"<<revtag<<" nodes "<<nodes<<" counts";
  for(auto c:cnt)cout<<" "<<c;cout<<endl;
 }
 for(int n=0;n<2;n++)for(int r=0;r<2;r++){
  cout<<"TOTAL "<<(n?4:2)<<" "<<r;
  for(auto c:total[n][r])cout<<" "<<c;cout<<endl;
 }
}
'''
with TemporaryDirectory() as d:
    src=Path(d)/"perm.cpp";src.write_text(cpp)
    exe=str(src.with_suffix(""))
    subprocess.run(["g++","-std=c++20","-O3","-march=native",str(src),"-o",exe],check=True)
    subprocess.run([exe],input="\n".join(cases),text=True,check=True)
```
