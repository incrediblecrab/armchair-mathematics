```python
import subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;
int pw[9],ng[2187],wt[2187],fr[2187];
uint16_t ad[2187][2187];
void init(){
 pw[0]=1;for(int i=1;i<=8;i++)pw[i]=3*pw[i-1];
 for(int i=1;i<2187;i++){wt[i]=wt[i/3]+i%3;ng[i]=3*ng[i/3]+(3-i%3)%3;}
 for(int i=0;i<2187;i++)for(int j=0;j<2187;j++)ad[i][j]=3*ad[i/3][j/3]+(i%3+j%3)%3;
}
string canon(const vector<int>&s,const vector<int>&t,int n){
 if((int)t.size()==n)return "";
 string best,tail;vector<vector<int>> next;
 for(int v:s){
  if(find(t.begin(),t.end(),v)!=t.end())continue;
  string b;for(int w:{v,ng[v]})for(int u:t)b+=char(fr[ad[w][u]]);
  if(!next.empty()&&b<best)continue;
  if(next.empty()||b>best){best=b;next.clear();}
  next.push_back(t);for(int w:{v,ng[v]})for(int u:t)next.back().push_back(ad[w][u]);
 }
 assert(!next.empty());
 if((int)next[0].size()!=n)for(auto &h:next)tail=max(tail,canon(s,h,n));
 return best+tail;
}
string key(int r,const vector<int>&B){
 int d=B.size(),k=min(d,r);vector<int>C,S;
 for(int i=0;i<k;i++)C.push_back(pw[i]);
 if(k==r)C.insert(C.end(),B.begin(),B.end());
 else for(int i=0;i<r;i++){int v=0;for(int j=0;j<d;j++)v+=pw[j]*(ng[B[j]]/pw[i]%3);C.push_back(v);}
 for(int x:C)if(!fr[x]++)S.push_back(x);
 auto s=string(1,char(fr[0]))+canon(S,{0},pw[k]);for(int x:C)--fr[x];return s;
}
vector<vector<int>> gen(int r){
 vector<vector<int>> cur(1);
 for(int d=1;d<=10-r;d++){
  vector<vector<int>> kids;unordered_set<string> seen;
  for(auto B:cur){
   vector<int> sums(1);for(int b:B){int m=sums.size();for(int z:{b,ng[b]})for(int i=0;i<m;i++)sums.push_back(ad[z][sums[i]]);}
   vector<pair<int,int>> eq;
   for(int i=1;i<r;i++)for(int j=i-1;j>=0;j--){
    bool same=true;for(int b:B)if(b/pw[i]%3!=b/pw[j]%3){same=false;break;}
    if(same){eq.push_back({i,j});break;}
   }
   for(int b=0;b<pw[r];b++){
    bool ok=true;for(auto [i,j]:eq)if(b/pw[i]%3<b/pw[j]%3){ok=false;break;}
    if(!ok)continue;
    for(int i=0;i<(int)sums.size()&&ok;i++)for(int t:{1,2}){
     int l=wt[i]+t+wt[ng[ad[sums[i]][t==1?b:ng[b]]]];if(l==14||l==15){ok=false;break;}
    }
    if(!ok)continue;
    B.push_back(b);if(seen.insert(key(r,B)).second)kids.push_back(B);B.pop_back();
   }
  }
  cur.swap(kids);
 }
 return cur;
}
vector<U> layers(const vector<int>&P,int n){
 vector<U>A(n),B(n);A[0]=1;for(int p:P){
  for(int x=0;x<n;x++)B[x]=A[x]|(A[ad[x][ng[p]]]<<1)|(A[ad[x][p]]<<2);
  swap(A,B);
 }return A;
}
long long visits[9];int base[2],indiv[2],cores[2],mx[2];map<int,int> patterns;
struct Test{
 int r,n;vector<int>P,T,O;vector<U>M,L;vector<unsigned char> paired;
 Test(int r,const vector<int>&B):r(r),n(pw[r]),paired(n){
  for(int i=0;i<r;i++)P.push_back(pw[i]);P.insert(P.end(),B.begin(),B.end());for(int p:P)paired[p]=1;
 }
 // Reject precisely when a new triple is disjoint from an old indexed triple.
 bool append(int x){
  int k=T.size(),m=M.size();
  for(int j=1;j<k;j++)for(int i=0;i<j;i++)if(ad[T[i]][T[j]]==ng[x]){
   U h=(1u<<i)|(1u<<j);
   for(int l=0;l<m;l++)if(!(M[l]&h)){M.resize(m);return false;}
   M.push_back(h|(1u<<k));
  }
  T.push_back(x);return true;
 }
 bool edge(int a,int b){
  int s=ad[a][b];return s && !paired[ng[s]] && !(L[s]&(3u<<12));
 }
 void cert(){
  vector<vector<long long>>f(16,vector<long long>(n));f[0][0]=1;
  for(int x:T)for(int j=15;j>=1;j--)for(int s=0;s<n;s++)f[j][s]+=f[j-1][ad[s][ng[x]]];
  assert(T.size()==29);cout<<"CANDIDATE rank "<<r<<" decimal little-endian ternary terms:";
  for(int x:T)cout<<" "<<x;cout<<" F(15,0)="<<f[15][0]<<endl;assert(!f[15][0]);exit(0);
 }
 // Each member of C is individually compatible with every subset of O so far.
 void dfs(const vector<int>&C,const vector<int>&sums,const vector<int>&sizes){
  int d=O.size();visits[d]++;
  for(int i=0;i+8-d<=(int)C.size();i++){
   int x=C[i];bool line=false;
   for(int a:O){int z=ng[ad[a][x]];if(find(O.begin(),O.end(),z)!=O.end()){line=true;break;}}
   if(line)continue;
   int m=M.size();if(!append(x))continue;O.push_back(x);
   if(d==7)cert();
   vector<int>next;
   for(int j=i+1;j<(int)C.size();j++){
    int y=C[j];if(!edge(x,y))continue;int xy=ad[x][y];bool ok=true;
    for(int h=1;h<(int)sums.size();h++)if(L[ad[sums[h]][xy]]&(3u<<(12-sizes[h]))){ok=false;break;}
    if(ok)next.push_back(y);
   }
   if((int)next.size()>=7-d){
    auto s=sums, k=sizes;
    for(int a:sums)s.push_back(ad[a][x]);for(int a:sizes)k.push_back(a+1);
    dfs(next,s,k);
   }
   O.pop_back();T.pop_back();M.resize(m);
  }
 }
 void run(){
  for(int p:P)if(!append(p)||!append(p))return;if(!append(0))return;
  bool hyper=true;for(int p:P)if(wt[p]%3!=1)hyper=false;base[hyper]++;
  if(hyper){
   vector<int>Z;for(int p:P)Z.push_back(ad[p][2]/3);
   U full=(1u<<21)-1;for(U l:layers(Z,n/3))full&=l;
   int mask=0;for(int j=0;j<=9;j++)if(full&(1u<<(15-j)))mask|=1<<j;
   patterns[mask]++;
  }
  auto A=layers(P,n);L.resize(n);for(int s=0;s<n;s++)L[s]=A[ng[s]];assert(!(L[0]&(3u<<14)));
  vector<int>C;for(int x=1;x<n;x++){
   if(paired[ng[x]]||(L[x]&(3u<<13)))continue;int m=M.size();
   if(append(x)){C.push_back(x);T.pop_back();M.resize(m);}
  }
  if(C.size()<8)return;indiv[hyper]++;
  while(C.size()>=8){
   vector<pair<int,int>>dc;
   for(int a:C){int deg=0;for(int b:C)if(a!=b&&edge(a,b))deg++;if(deg>=7)dc.push_back({deg,a});}
   int k=C.size();C.clear();if((int)dc.size()==k)sort(dc.begin(),dc.end());
   for(auto [v,a]:dc)C.push_back(a);if((int)C.size()==k)break;
  }
  if(C.size()<8)return;cores[hyper]++;mx[hyper]=max(mx[hyper],int(C.size()));
  dfs(C,{0},{0});
 }
};
int main(){
 init();
 for(int r:{7,6,5,4}){
  auto bs=gen(r);cout<<"rank "<<r<<" eligible "<<bs.size()<<endl;
  fill(base,base+2,0);fill(indiv,indiv+2,0);fill(cores,cores+2,0);fill(mx,mx+2,0);fill(visits,visits+9,0);patterns.clear();
  for(int i=0;i<(int)bs.size();i++){
   Test(r,bs[i]).run();
   if((i+1)%1000==0)cout<<"processed "<<i+1<<" classes at rank "<<r<<endl;
  }
  cout<<"rank "<<r<<" inside-span exhausted; base, individuals>=8, 7-core, max-core (ordinary then hyperplane):";
  for(int u:{0,1})cout<<" ["<<base[u]<<","<<indiv[u]<<","<<cores[u]<<","<<mx[u]<<"]";
  cout<<"\nDFS nodes:";for(int i=0;i<8;i++)cout<<" "<<visits[i];
  cout<<"\nquotient full masks (bit j for j singleton terms), frequency:";for(auto [k,v]:patterns)cout<<" "<<k<<":"<<v;cout<<endl;
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p/"s.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","s"],cwd=p,check=True)
    try:
        subprocess.run(["./s"],cwd=p,check=True,timeout=277)
    except subprocess.TimeoutExpired:
        print("Time limit; only explicitly exhausted ranks count.")
```
