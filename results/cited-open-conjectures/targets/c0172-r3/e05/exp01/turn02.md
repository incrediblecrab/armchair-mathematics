```python
from pathlib import Path
import subprocess, numpy as np
w = Path("/tmp/quad12-g37owuy5")
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
int pc(int x){return __builtin_popcount((unsigned)x);}
int lo(int x){return __builtin_ctz((unsigned)x);}
U edge(int i,int j){if(i>j)swap(i,j);return 1ULL<<(j*(j-1)/2+i);}
int A[13],opp[13][13],n;
void decode(U g){
 fill(A,A+13,0);
 for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(g&edge(i,j)){
   A[i]|=1<<j; A[j]|=1<<i;
 }
}
void faces(U g){
 decode(g);
 A[n]=15;for(int i=0;i<4;i++)A[i]|=1<<n;
 for(int i=0;i<=n;i++)fill(opp[i],opp[i]+13,0);
 for(int k=2;k<=n;k++)for(int j=1;j<k;j++)if(A[k]>>j&1){
  for(int m=A[k]&A[j]&((1<<j)-1);m;m&=m-1){
   int i=lo(m),rest=((2<<n)-1)^((1<<i)|(1<<j)|(1<<k));
   int seen=rest&-rest,q=seen;
   while(q){int v=lo(q);q&=q-1;int add=A[v]&rest&~seen;seen|=add;q|=add;}
   if(seen==rest){
    opp[i][j]|=1<<k;opp[j][i]|=1<<k;opp[k][j]|=1<<i;
    opp[j][k]|=1<<i;opp[i][k]|=1<<j;opp[k][i]|=1<<j;
   }
  }
 }
 for(int i=0;i<=n;i++)for(int m=A[i];m;m&=m-1)assert(pc(opp[i][lo(m)])==2);
}
U rooted(int shift,int dir){
 int id[13],seen[13]={},b[4];fill(id,id+13,-1);
 for(int i=0;i<4;i++){b[i]=(shift+dir*i+8)%4;id[b[i]]=i;}
 int next=4;
 struct T{int u,v,prev;};T q[128];int h=0,t=0;
 for(int i=0;i<4;i++)q[t++]={b[i],b[(i+1)%4],n};
 while(h<t){
  auto [u,v,p]=q[h++];
  if(seen[u]>>v&1)continue;
  seen[u]|=1<<v;seen[v]|=1<<u;
  int k=lo(opp[u][v]^(1<<p));assert(k!=n);
  if(id[k]<0)id[k]=next++;
  q[t++]={u,k,v};q[t++]={k,v,u};
 }
 assert(next==n);
 U g=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(A[i]>>j&1)g|=edge(id[i],id[j]);
 return g;
}
int neq[12],order_[12],earlier[12],checks[12][12],cnt[12],P[4];
int stamp[65536],epoch; vector<uint16_t> records;
int mask4(int a){
 return !!(P[0]&a) | ((!!(P[1]&a))<<1) | ((!!(P[2]&a))<<2) | ((!!(P[3]&a))<<3);
}
bool valid_big(int d){
 for(int i=0;i<cnt[d];i++)if(pc(mask4(checks[d][i]))<3)return false;
 return true;
}
void dfs(int d){
 if(d==n){
  int x=mask4(A[0])|(mask4(A[1])<<4)|(mask4(A[2])<<8)|(mask4(A[3])<<12);
  if(stamp[x]!=epoch){stamp[x]=epoch;records.push_back(x);}
  return;
 }
 int v=order_[d],bit=1<<v,forbid=earlier[d];
 for(int c=0;c<4;c++)if(!(P[c]&forbid)){
  P[c]^=bit;if(valid_big(d))dfs(d+1);P[c]^=bit;
 }
}
void prep(U g){
 decode(g);fill(neq,neq+12,0);fill(cnt,cnt+12,0);
 for(int v=4;v<n;v++)if(pc(A[v])==3)
  for(int m=A[v];m;m&=m-1){int i=lo(m);neq[i]|=A[v]^(1<<i);}
 int used=15;
 for(int d=4;d<n;d++){
  int best=-1,score=-1;
  for(int v=4;v<n;v++)if(!(used>>v&1)){
   int s=12*pc(neq[v]&used);
   for(int j=4;j<n;j++)if((A[j]>>v&1)&&pc(A[j])>3){
    int rem=pc(A[j]&~used);s+=rem==1?11:rem==2?3:1;
   }
   if(s>score){score=s;best=v;}
  }
  order_[d]=best;earlier[d]=neq[best]&used;used|=1<<best;
  for(int j=4;j<n;j++)if(pc(A[j])>3&&(A[j]>>best&1)&&!(A[j]&~used))
   checks[d][cnt[d]++]=A[j];
 }
 for(int j=4;j<n;j++)if(pc(A[j])>3&&!(A[j]&~15))checks[3][cnt[3]++]=A[j];
}
void tables(FILE* out,U g){
 prep(g);fwrite(&g,8,1,out);
 for(int b=0;b<=1;b++)for(int c=0;c<=b+1;c++)for(int d=0;d<=max(b,c)+1;d++){
  int colors[4]={0,b,c,d};fill(P,P+4,0);bool ok=true;
  for(int j=0;j<4;j++){if(P[colors[j]]&neq[j])ok=false;P[colors[j]]|=1<<j;}
  records.clear();++epoch;if(ok&&valid_big(3))dfs(4);
  sort(records.begin(),records.end());uint16_t size=records.size();
  assert(size==records.size());fwrite(&size,2,1,out);fwrite(records.data(),2,size,out);
 }
}
int main(int argc,char**argv){
 n=atoi(argv[2]);char file[64];sprintf(file,"raw%d",n);
 if(argv[1][0]=='r'){
  FILE*f=fopen(file,"rb");assert(f);set<U>seen,reps;U g;int count=0;
  while(fread(&g,8,1,f)){
   ++count;faces(g);U r=rooted(0,1);if(seen.count(r))continue;
   U mn=r;
   for(int d:{1,-1})for(int s=0;s<4;s++){U x=rooted(s,d);mn=min(mn,x);seen.insert(x);}
   reps.insert(mn);
  }
  assert((int)seen.size()==count);fclose(f);sprintf(file,"rep%d",n);f=fopen(file,"wb");assert(f);
  for(auto x:reps)fwrite(&x,8,1,f);fclose(f);
  printf("order %d: %d rooted, %zu modulo dihedral symmetry\n",n,count,reps.size());
 }else{
  int start=atoi(argv[3]),end=atoi(argv[4]);sprintf(file,"rep%d",n);FILE*f=fopen(file,"rb");assert(f);
  fseek(f,8L*start,SEEK_SET);sprintf(file,"tab%d_%d",n,start);FILE*out=fopen(file,"wb");assert(out);
  auto t=chrono::steady_clock::now();U g;int i=start;
  for(;i<end&&fread(&g,8,1,f);i++)tables(out,g);
  printf("tables n=%d [%d,%d), bytes=%ld, seconds=%.2f\n",n,start,i,ftell(out),
    chrono::duration<double>(chrono::steady_clock::now()-t).count());
  fclose(f);fclose(out);
 }
}
'''
(w/"local.cpp").write_text(src)
subprocess.run(["g++","-O3","-march=native","-std=c++17","local.cpp","-o","local"],cwd=w,check=True)
for n in range(4,12):
    np.load(w/f"q{n}.npy").tofile(w/f"raw{n}")
    subprocess.run(["./local","r",str(n)],cwd=w,check=True)
for n in range(4,12):
    subprocess.run(["./local","t",str(n),"0",str(200 if n==11 else 1000000)],cwd=w,check=True)
```
