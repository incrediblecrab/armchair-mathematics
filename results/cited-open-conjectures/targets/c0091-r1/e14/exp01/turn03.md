```python
from pathlib import Path
import subprocess
Path("shores.cpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
using B=unsigned char;
struct Part {int k,j,aut,m; array<B,46> e{};};
vector<Part> parts[13][6];
FILE *out[13]; long long connected[13]{},total[13]{};
void emit(const Part &p){
 uint32_t a=p.aut;
 assert(p.j==5 && 2*p.m==3*p.k+10);
 fwrite(&a,4,1,out[p.k]); fwrite(p.e.data(),2*p.m,1,out[p.k]); total[p.k]++;
}
void add(const Part &p){
 if(p.j==5){connected[p.k]++;emit(p);}else parts[p.k][p.j].push_back(p);
}
struct Core{
 int n,m,A[12][12]{},x[18],y[18],ids[12][12]{},w[18]{},p[12],ord[12];
 vector<array<B,18>> actions;
 void autos(int d,int used){
  if(d==n){
   array<B,18> ac{};
   for(int i=0;i<m;i++)ac[i]=ids[p[x[i]]][p[y[i]]]+i-ids[x[i]][y[i]];
   actions.push_back(ac);return;
  }
  int u=ord[d];
  for(int v=0;v<n;v++)if(!(used>>v&1) && A[u][u]==A[v][v]){
   bool ok=true;
   for(int h=0;h<d && ok;h++)ok=A[u][ord[h]]==A[v][p[ord[h]]];
   if(ok){p[u]=v;autos(d+1,used|(1<<v));}
  }
 }
 void decorate(int d,int sum){
  if(d<m){
   bool rep=d && x[d]==x[d-1] && y[d]==y[d-1];
   int lo=x[d]==y[d]?2:0;if(rep)lo=max({lo,w[d-1],1});
   for(int t=lo;t+sum<=5;t++){w[d]=t;decorate(d+1,sum+t);}
   return;
  }
  if(!sum)return;
  int stabilizer=0;
  for(auto &ac:actions){
   int i=0;while(i<m && w[i]==w[ac[i]])i++;
   if(i<m && w[i]>w[ac[i]])return;
   stabilizer+=i==m;
  }
  int repeat=1;
  for(int i=0;i<m;i++){
   if(x[i]==y[i])stabilizer*=2;
   repeat=(i && x[i]==x[i-1] && y[i]==y[i-1] && w[i]==w[i-1])?repeat+1:1;
   stabilizer*=repeat;
  }
  Part q{n,sum,stabilizer,0};int v=n;
  auto edge=[&](int a,int b){q.e[2*q.m]=a;q.e[2*q.m+1]=b;q.m++;};
  for(int i=0;i<m;i++){
   int a=x[i];for(int h=0;h<w[i];h++){edge(a,v);a=v++;}edge(a,y[i]);
  }
  add(q);
 }
 void run(FILE *f,int k){
  n=k;m=3*n/2;
  for(int i=0;i<m;i++){
   int a,b;assert(fscanf(f,"%d%d",&a,&b)==2);x[i]=a;y[i]=b;
   if(!A[a][b])ids[a][b]=ids[b][a]=i;
   A[a][b]++;if(a!=b)A[b][a]++;
  }
  int used=0;
  for(int d=0;d<n;d++){
   int score=-1;
   for(int i=0;i<n;i++)if(!(used>>i&1)){
    int s=A[i][i];for(int h=0;h<d;h++)s+=10*A[i][ord[h]];
    if(s>score)score=s,ord[d]=i;
   }
   used|=1<<ord[d];
  }
  autos(0,0);decorate(0,0);
 }
};
struct Choice{int k,j,i;}; vector<Choice> stack_;
void combine(int K,int k,int j,int first,int index){
 if(j==0){
  if(k || stack_.size()<2)return;
  Part q{K,5,1,0};int ku=0,jp=K,r=0;Choice last{-1,-1,-1};
  for(auto c:stack_){
   const auto &s=parts[c.k][c.j][c.i];
   r=(c.k==last.k && c.j==last.j && c.i==last.i)?r+1:1;last=c;
   q.aut*=r*s.aut;
   for(int h=0;h<2*s.m;h++){
    int u=s.e[h];q.e[2*q.m+h]=u<s.k?ku+u:jp+u-s.k;
   }
   q.m+=s.m;ku+=s.k;jp+=s.j;
  }
  emit(q);return;
 }
 for(int id=first;id<28;id++){
  int a=2*(id/4),b=id%4+1;
  if(a>k || b>j || (b==j && a!=k))continue;
  if(a==k && j>b && j-b<3)continue;
  auto &g=parts[a][b];
  for(int i=(id==first?index:0);i<(int)g.size();i++){
   stack_.push_back({a,b,i});combine(K,k-a,j-b,id,i);stack_.pop_back();
  }
 }
}
int main(){
 char name[32];for(int k=0;k<=12;k+=2){sprintf(name,"b%d.bin",k);out[k]=fopen(name,"wb");assert(out[k]);}
 for(int j=3;j<=5;j++){
  Part p{0,j,2*j,j};for(int i=0;i<j;i++){p.e[2*i]=i;p.e[2*i+1]=(i+1)%j;}add(p);
 }
 FILE *f=fopen("cores.dat","r");assert(f);int k;
 while(fscanf(f,"%d",&k)==1){Core c;c.run(f,k);}fclose(f);
 for(int k=0;k<=12;k+=2){
  combine(k,k,5,0,0);fclose(out[k]);
  printf("order %d: connected %lld including disconnected %lld\n",k+5,connected[k],total[k]);
 }
}
''')
subprocess.run(["g++","-O3","-std=c++17","shores.cpp","-o","shores"],check=True)
subprocess.run(["./shores"],check=True)
```
