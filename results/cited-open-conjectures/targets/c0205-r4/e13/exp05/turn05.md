```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint64_t;
using W=uint16_t;
using B=uint8_t;
int pc(int x){return __builtin_popcount((unsigned)x);}
int lb(int x){return __builtin_ctz((unsigned)x);}
int row(U a,int i){return (a>>(8*i))&255;}
int col(U a,int j){int x=0;for(int i=0;i<8;i++)x|=((a>>(8*i+j))&1)<<i;return x;}
vector<U> generate(){
 vector<int> blocks[625];int p[]={1,5,25,125};
 for(int m=0;m<65536;m++){
  int code=0;bool ok=true;
  for(int i=0;i<4;i++){ok&=pc((m>>(4*i))&15)==2+(i>=2);
   int d=4;for(int j=0;j<4;j++)d-=(m>>(4*j+i))&1;code+=p[i]*d;}
  if(ok)blocks[code].push_back(m);
 }
 vector<U>a;a.reserve(3290976);
 for(int m=0;m<65536;m++)if(pc(m)==6){
  int rs=0,cs=0;U f=0x2010;
  for(int i=0;i<4;i++){int z=(m>>(4*i))&15;rs+=p[i]*pc(z);f|=U(z)<<(32+8*i);
   for(int j=0;j<4;j++)cs+=p[j]*((z>>j)&1);}
  for(int x:blocks[cs]){U t=f;for(int i=0;i<4;i++)t|=U((x>>(4*i))&15)<<(8*i);
   for(int y:blocks[rs]){U b=t;for(int i=0;i<4;i++)for(int j=0;j<4;j++)
    if(y>>(4*j+i)&1)b|=U(1)<<(36+8*i+j);a.push_back(b);}
  }
 }
 assert(a.size()==3290976);return a;
}
B zeroR[65536],can[65536];
int pred[256],bit[256];
void unions(U a,B *out){out[0]=0;for(int i=1;i<256;i++)out[i]=out[pred[i]]|row(a,bit[i]);}
struct Query{W local[6],rect[6][16];B len[6];};
int queries(U a,Query&q){
 B un[256];unions(a,un);int s=0,h=0;
 for(int u=4;u<8;u++)for(int v=0;v<4;v++)if(row(a,u)>>v&1){
  int oth=col(a,v)^(1<<u),opt=255^(1<<u)^oth;
  q.local[h]=((row(a,u)^(1<<v))<<8)|oth;q.len[h]=0;
  for(int t=opt;;t=(t-1)&opt){
   int T=t|(1<<u),I=un[T]^(1<<v),z=(I<<8)|(255^T);
   if(can[z])q.rect[h][q.len[h]++]=z;
   if(!t)break;
  }
  s+=q.len[h++]>0;
 }assert(h==6);return s;
}
using Bits=array<U,4>;
Bits supers[256];
bool match3(U a,int I,int J){
 int x=lb(I);I&=I-1;int y=lb(I),z=lb(I&(I-1));
 for(int rx=row(a,x)&J;rx;rx&=rx-1){
  int rem=J^(rx&-rx);
  for(int ry=row(a,y)&rem;ry;ry&=ry-1)if(row(a,z)&(rem^(ry&-ry)))return true;
 }return false;
}
void badrect(U a,Bits*bad){
 fill(bad,bad+256,Bits{});
 for(int I=1;I<256;I++)if(pc(I)==3){
  for(int J=1;J<256;J++)if(pc(J)==3&&match3(a,I,J))
   for(int d=0;d<4;d++)bad[I][d]|=supers[J][d];
 }else if(pc(I)>3){
  for(int t=I;t;t&=t-1)for(int d=0;d<4;d++)bad[I][d]|=bad[I^(t&-t)][d];
 }
}
bool covered(const Bits*bad,int z){return !(bad[z>>8][(z>>6)&3]>>(z&63)&1);}
int score(const Bits*bad,const Query&q){
 for(int z:q.local)if(!covered(bad,z))return -1;
 int s=0;for(int i=0;i<6;i++)for(int k=0;k<q.len[i];k++)
  if(covered(bad,q.rect[i][k])){s++;break;}
 return s;
}
void adj(U a,U b,int*out){
 for(int i=0;i<8;i++){out[i]=row(a,i)<<8;out[8+i]=row(b,i);}
}
int reach(const int*out,int u,int S){
 int seen=0,todo=1<<u;
 while(todo){seen|=todo;int z=0;for(int t=todo;t;t&=t-1)z|=out[lb(t)];
  todo=z&~(seen|S);}
 return seen;
}
vector<int>del;
int strongcount(U a,U b){
 int out[16],in[16]={};adj(a,b,out);
 for(int u=0;u<16;u++)for(int t=out[u];t;t&=t-1)in[lb(t)]|=1<<u;
 int count=0;for(int S:del){int all=65535^S,u=lb(all);
  count+=reach(out,u,S)==all&&reach(in,u,S)==all;}
 return count;
}
void verify(U a,U b){
 printf("pair %016llx %016llx, strong deletions %d/137\n",
        (unsigned long long)a,(unsigned long long)b,strongcount(a,b));
 int out[16];adj(a,b,out);
 for(int d=0;d<2;d++){
  U m=d?b:a,n=d?a:b;
  for(int x=4;x<8;x++)for(int y=0;y<4;y++)if(row(m,x)>>y&1){
   assert(!match3(n,row(m,x)^(1<<y),col(m,y)^(1<<x)));
   int u=x+8*d,v=y+8*(1-d);out[u]^=1<<v;int count=0,first=-1;
   for(int S:del)if(!(S&((1<<u)|(1<<v)))&&!(reach(out,u,S)&(1<<v))){
    if(!count)first=S;count++;}
   out[u]^=1<<v;
   printf("  %d->%d separators %d",u,v,count);
   if(count)printf(" first mask %04x",first);puts("");
  }
 }
}
int main(){
 setvbuf(stdout,nullptr,_IOLBF,0);
 for(int i=1;i<256;i++){pred[i]=i&(i-1);bit[i]=lb(i);}
 for(int s=0;s<65536;s++)if(pc(s)<=2)del.push_back(s);assert(del.size()==137);
 for(int J=0;J<256;J++)for(int t=0;t<256;t++)if((t&J)==J)supers[J][t/64]|=U(1)<<(t%64);
 auto all=generate();
 // Independent of the flow test and of any label symmetry: tabulate every
 // empty rectangle by the largest empty column set for each row set.
 for(U a:all){B un[256];unions(a,un);
  for(int I=0;I<256;I++)zeroR[(I<<8)|(255^un[I])]=1;}
 for(int b=1;b<256;b*=2)for(int z=0;z<65536;z++)if(!(z&b))zeroR[z]|=zeroR[z|b];
 copy(zeroR,zeroR+65536,can);
 for(int k=0;k<2;k++){
  array<B,65536>prev;copy(can,can+65536,prev.begin());
  for(int z=0;z<65536;z++)for(int t=z;t&&!can[z];t&=t-1)can[z]|=prev[z^(t&-t)];
 }
 printf("empty/coverable rectangles %d %d\n",count(zeroR,zeroR+65536,1),count(can,can+65536,1));
 vector<U>three;vector<Query>q3;int hist[7]={};
 for(U a:all){Query q{};int n=queries(a,q);hist[n]++;
  if(n==3){three.push_back(a);q3.push_back(q);}}
 printf("labeled no-symmetry eligibility histogram:");for(int n:hist)printf(" %d",n);puts("");
 verify(0xf0f00fc30d0e231cULL,0xf0f047870d0d2a1aULL);
 int N=three.size();assert(N==3376);
 vector<int8_t> scores(N*N);Bits bad[256];
 for(int j=0;j<N;j++){badrect(three[j],bad);
  for(int i=0;i<N;i++)scores[j*N+i]=score(bad,q3[i]);}
 U localhist[7]={};
 for(int j=0;j<N;j++)for(int i=0;i<N;i++){
  int a=scores[j*N+i],b=scores[i*N+j];if(a>=0&&b>=0)localhist[a+b]++;}
 printf("both directions individually eligible for 3: %d pairs; local-survivor histogram by actual separable heavy arcs:",N*N);
 for(U n:localhist)printf(" %llu",(unsigned long long)n);puts("");
 for(int k=6;k>=0;k--)if(localhist[k]){
  for(int j=0;j<N;j++)for(int i=0;i<=j;i++){
   int a=scores[j*N+i],b=scores[i*N+j];
   if(a>=0&&b>=0&&a+b==k&&strongcount(three[i],three[j])==137){
    printf("best strongly 3-connected local survivor in 3-by-3 eligibility subfamily: %d/12\n",k);
    verify(three[i],three[j]);return 0;
   }
  }
 }
 puts("no strongly 3-connected local survivor in the 3-by-3 eligibility subfamily");
}
'''
with TemporaryDirectory(prefix="cutcheck-") as tmp:
    p=Path(tmp)
    (p/"s.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-march=native","s.cpp","-o","s"],cwd=p,check=True)
    subprocess.run(["./s"],cwd=p,check=True,timeout=277)
```
