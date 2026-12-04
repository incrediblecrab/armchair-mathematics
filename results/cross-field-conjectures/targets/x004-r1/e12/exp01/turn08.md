```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

schedules = [
    "0110111111 0111011111 0111101111".split(),
    ("0010101111 0010110111 0010111011 0010111101 0011001111 "
     "0011010111 0011011011 0011011101 0011100111 0011101011 "
     "0011101101 0011110101 0101010111 0101011011 0101101011").split()]
jobs = [
    ("22:23023230 11:62486284 11:21646412 11:63416431 11:32426436 "
     "00:86424826 00:24545425 22:35256236 00:24672746 11:56361531 "
     "00:24572574 11:16433614 11:63461431 11:25447257 00:65315361 "
     "22:10130103 22:53173571 11:16242461 11:73531571 22:34161436").split(),
    ("1331:042402 4224:212121 1221:153135 1001:202303 2112:452542 "
     "1001:310301 1313:141224 4242:646242 4224:642462 0110:135153 "
     "3131:342423 1331:315315 4224:132231 2112:143134 3322:264264 "
     "2424:323232 4224:235325 1313:110220 1331:131030 4224:042402").split()]
cases=[]
for g in range(2):
    for h,v in enumerate(jobs[g]):
        a,b=v.split(":")
        s=schedules[g][h%len(schedules[g])]
        for rev in range(2):
            A,B=(b,a) if rev else (a,b)
            S=tuple(int(i)^rev for i in s)
            r=[list(range(12)),list(range(12))]
            ix=[0,0]; visited=set()
            for i in S:
                visited.add(tuple(map(tuple,r)))
                k=int((A,B)[i][ix[i]]);ix[i]+=1
                r[i][k],r[i][k+1]=r[i][k+1],r[i][k]
            assert len(visited)==10 and all(t==list(range(12)) for t in r)
            cases.append(f"{g} {h} {rev} {''.join(map(str,S))} {A} {B}")

cpp=r'''
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using P=array<int,12>;
using W=long long;
constexpr int F=4095;
P R[11][2],rankof[11][2],perm;
int I[10],K[10],X[10],Y[10],res[10],ready[10],qprefix[10][13];
struct Pair {int t,u;vector<pair<int,int>> inv[2];};
vector<Pair> back;
W fact[13],tot[2][2][4],C[4];
void prepare(string s,string a,string b){
 int ix[2]={};for(auto &r:R[0])iota(r.begin(),r.end(),0);
 for(int t=0;t<10;t++){
  int i=I[t]=s[t]-48,k=K[t]=(i?b:a)[ix[i]++]-48;
  auto &r=R[t][i];X[t]=r[k];Y[t]=r[k+1];
  for(int j:{0,1})R[t+1][j]=R[t][j];
  swap(R[t+1][i][k],R[t+1][i][k+1]);
  ready[t]=1+*max_element(R[t][1].begin(),R[t][1].begin()+k+2);
  for(int d=0;d<=12;d++){
   int h=0;while(h<12&&R[t][1][h]<d)h++;qprefix[t][d]=h;
  }
 }
 for(int t=0;t<=10;t++)for(int i:{0,1})for(int j=0;j<12;j++)rankof[t][i][R[t][i][j]]=j;
 back.clear();
 for(int t=0;t<10;t++)for(int u=t+1;u<10;u++)
 if(I[t]==I[u]&&X[t]==Y[u]&&Y[t]==X[u]){
  Pair e{t,u,{}};
  for(int i:{0,1})for(int j=0;j<12;j++)for(int k=0;k<j;k++)
   if((rankof[t][i][k]<rankof[t][i][j])!=(rankof[u+1][i][k]<rankof[u+1][i][j]))
    e.inv[i].emplace_back(j,k);
  back.push_back(e);
 }
}
bool activate(int t,int a,int b){
 // The two report prefixes above the pair must both be exhausted,
 // on precisely the mover's parity, before either endpoint is taken.
 int seen=0,m=0;
 for(int k=0;k<a;k++)m|=1<<R[t][0][k];
 for(int k=0;k<b;k++)m|=1<<perm[R[t][1][k]];
 int n=popcount((unsigned)m);
 if(n%2!=I[t])return false;
 int j=0,k=0;
 for(int h=0;h<n;h++){
  if(h%2==0){
   while(j<a&&(seen>>R[t][0][j]&1))j++;
   if(j==a)return false;
   seen|=1<<R[t][0][j++];
  }else{
   while(k<b&&(seen>>perm[R[t][1][k]]&1))k++;
   if(k==b)return false;
   seen|=1<<perm[R[t][1][k++]];
  }
 }
 assert(seen==m);res[t]=F^m;return true;
}
bool opposite(const Pair&e,int d,int used){
 int R=res[e.t];if(R!=res[e.u])return false;
 for(auto [j,k]:e.inv[0])if((R>>j&1)&&(R>>k&1))return false;
 int free=popcount((unsigned)(R&~used));
 for(auto [j,k]:e.inv[1]){
  if(j<d&&!(R>>perm[j]&1))continue;
  if(k<d&&!(R>>perm[k]&1))continue;
  if(free>=(j>=d)+(k>=d))return false;
 }
 return true;
}
int rr(int t){
 int own=0,used=0,j=0,k=0;
 for(int h=0;h<12;h++){
  int x;
  if(h%2){while(used>>perm[R[t][1][k]]&1)k++;x=perm[R[t][1][k++]];}
  else{while(used>>R[t][0][j]&1)j++;x=R[t][0][j++];own|=1<<x;}
  used|=1<<x;
 }
 return own;
}
void dfs(int d,int used,int ok){
 for(int t=0;t<10;t++)if(!(ok>>t&1)){
  int a,b;
  if(I[t]){
   if(d<ready[t])continue;
   b=K[t];a=min(rankof[t][0][perm[X[t]]],rankof[t][0][perm[Y[t]]]);
  }else{
   int L=qprefix[t][d];if(d==0||L==qprefix[t][d-1])continue;
   a=K[t];b=0;
   while(b<L&&perm[R[t][1][b]]!=X[t]&&perm[R[t][1][b]]!=Y[t])b++;
   if(b==L)continue;
  }
  if(!activate(t,a,b)){C[0]+=fact[12-d];return;}
  ok|=1<<t;
 }
 for(auto &e:back)if((ok>>e.t&1)&&(ok>>e.u&1)&&opposite(e,d,used)){
  C[1]+=fact[12-d];return;
 }
 if(d<12){
  for(int v=F^used;v;v&=v-1){
   int bit=v&-v;perm[d]=countr_zero((unsigned)bit);dfs(d+1,used|bit,ok);
  }
  return;
 }
 assert(ok==1023);int A[11];for(int t=0;t<=10;t++)A[t]=rr(t);
 for(int t=0;t<10;t++){
  assert(A[t]!=A[t+1]);
  for(int u=t+1;u<10;u++)if(I[t]==I[u]&&
   (A[t]&~A[t+1])==(A[u+1]&~A[u])&&(A[u]&~A[u+1])==(A[t+1]&~A[t])){C[2]++;return;}
 }
 if(!C[3]){cout<<"NEEDS UTILITIES q:";for(int j:perm)cout<<" "<<j;cout<<endl;}
 C[3]++;
}
int main(){
 fact[0]=1;for(int i=1;i<=12;i++)fact[i]=i*fact[i-1];
 string s,a,b;int g,h,rev,jobs=0;
 while(cin>>g>>h>>rev>>s>>a>>b){
  prepare(s,a,b);fill(C,C+4,0);dfs(0,0,0);
  assert(accumulate(C,C+4,0LL)==fact[12]);
  if(C[3])cout<<"OPEN "<<g<<":"<<h<<":"<<rev<<" "<<C[3]<<endl;
  for(int k=0;k<4;k++)tot[g][rev][k]+=C[k];jobs++;
 }
 cout<<"Checked "<<jobs<<" shards. Columns: inactive, reversed residual, reversed gain, survivor.\n";
 for(int g:{0,1})for(int r:{0,1}){
  cout<<"split "<<(g?4:2)<<" assignment "<<r;
  for(auto c:tot[g][r])cout<<" "<<c;cout<<"\n";
 }
}
'''
with TemporaryDirectory() as d:
    src=Path(d)/"shards.cpp"
    src.write_text(cpp)
    exe=str(src.with_suffix(""))
    subprocess.run(["g++","-std=c++20","-O3","-march=native",str(src),"-o",exe],check=True)
    subprocess.run([exe],input="\n".join(cases),text=True,check=True)
```
