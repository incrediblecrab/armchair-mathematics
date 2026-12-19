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
#include <cstring>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int B=64,K=56,Q=K*K,H=24;
int pc(int x){return __builtin_popcount((unsigned)x);}
int lb(int x){return __builtin_ctz((unsigned)x);}
int row(U a,int i){return (a>>(8*i))&255;}
int col(U a,int j){int x=0;for(int i=0;i<8;i++)x|=((a>>(8*i+j))&1)<<i;return x;}
U rs(U a,int i){U x=((a>>(8*i))^(a>>(8*i+8)))&255;return a^(x<<(8*i))^(x<<(8*i+8));}
U cs(U a,int i){U x=((a>>i)^(a>>(i+1)))&0x0101010101010101ull;return a^(x<<i)^(x<<(i+1));}
U gen(U a,int k){switch(k){
case 0:return cs(rs(a,0),4);case 1:return rs(a,2);case 2:return cs(a,6);
case 3:return cs(rs(a,4),0);case 4:return rs(a,6);default:return cs(a,2);}}
int triple[K],idx[256],mate[]={3,5,4,0,2,1};
int root[Q],par[Q],dim[Q],ord[Q],im[Q][64],nr;
U sel[3][256],lo[6],xm[6][6];
void init(){
 int n=0;for(int x=0;x<256;x++)if(pc(x)==3){triple[n]=x;idx[x]=n++;}
 assert(n==K);
 for(int j=0;j<K;j++){int x=triple[j];for(int h=0;h<3;h++,x&=x-1)
  for(int m=0;m<256;m++)if(m&(x&-x))sel[h][m]|=U(1)<<j;}
 for(int i=0;i<64;i++)for(int d=0;d<6;d++){
  if(!(i>>d&1))lo[d]|=U(1)<<i;
  for(int e=d+1;e<6;e++)if((i>>d&1)&&!(i>>e&1))xm[d][e]|=U(1)<<i;
 }
 int rd[]={0,2,-1,4,6,-1},cd[]={4,-1,6,0,-1,2};
 auto sw=[](int x,int i){if(i<0)return x;int b=((x>>i)^(x>>(i+1)))&1;return x^(b<<i)^(b<<(i+1));};
 fill(root,root+Q,-1);int used=0;
 for(int q=0;q<Q;q++)if(root[q]<0){
  int c=nr++;im[c][0]=q;root[q]=c;par[q]=-1;ord[used++]=q;
  for(int d=0;d<6;d++)for(int g=0;g<(1<<d);g++){
   int h=im[c][g],z=K*idx[sw(triple[h/K],rd[d])]+idx[sw(triple[h%K],cd[d])];
   im[c][g+(1<<d)]=z;
   if(root[z]<0){root[z]=c;par[z]=h;dim[z]=d;ord[used++]=z;}
   assert(root[z]==c);
  }
 }assert(used==Q);
}
inline U flip(U x,int d){int s=1<<d;return ((x&lo[d])<<s)|((x>>s)&lo[d]);}
inline U ex(U x,int d,int e){int s=(1<<e)-(1<<d);U t=(x^(x>>s))&xm[d][e];return x^t^(t<<s);}
inline U phi(U x){return ex(ex(ex(x,0,3),1,5),2,4);}
U act(U a,int g,bool rev){for(int d=0;d<6;d++)if(g>>d&1)a=gen(a,rev?mate[d]:d);return a;}
bool direct(U r,int I,int J){
 for(int a=I;a;a&=a-1)for(int b=I^(a&-a);b;b&=b-1){
  int k=I^(a&-a)^(b&-b),j0=J&-J,j1=(J^j0)&-(J^j0),j2=J^j0^j1;
  if((row(r,lb(a))&j0)&&(row(r,lb(b))&j1)&&(row(r,lb(k))&j2))return false;
 }return true;
}
void pack(U a,U*dst){
 U good[K];for(int i=0;i<K;i++){
  int I=triple[i],x=row(a,lb(I));I&=I-1;int y=row(a,lb(I));I&=I-1;int z=row(a,lb(I));
  U hit=0;for(int j=0;j<3;j++){int k=(j+1)%3,l=(j+2)%3;
   hit|=sel[j][x]&((sel[k][y]&sel[l][z])|(sel[l][y]&sel[k][z]));}
  good[i]=~hit;
 }
 for(int c=0;c<nr;c++){U w=0;for(int g=0;g<64;g++){int q=im[c][g];w|=((good[q/K]>>(q%K))&1)<<g;}dst[c*B]=w;}
}
void expand(const U*src,U*dst,bool rev){
 for(int t=0;t<Q;t++){int q=ord[t],p=par[q];U*out=dst+q*B;
  if(p<0){const U*in=src+root[q]*B;if(rev)for(int j=0;j<B;j++)out[j]=phi(in[j]);else memcpy(out,in,sizeof(U)*B);}
  else{const U*in=dst+p*B;int d=rev?mate[dim[q]]:dim[q];for(int j=0;j<B;j++)out[j]=flip(in[j],d);}
 }
}
using Queries=array<int,6>;
Queries query(U a){Queries z{};int n=0;for(int u=4;u<8;u++)for(int v=0;v<4;v++)if(row(a,u)>>v&1){
 int I=row(a,u)^(1<<v),J=col(a,v)^(1<<u);assert(pc(I)==3&&pc(J)==3&&n<6);z[n++]=idx[I]*K+idx[J];}
 assert(n==6);return z;
}
vector<U> rep,wt;vector<Queries>qs;
void prep(){
 vector<int> blocks[625];int pow5[]={1,5,25,125};
 for(int m=0;m<65536;m++){
  int code=0;bool ok=true;for(int i=0;i<4;i++){ok&=pc((m>>(4*i))&15)==2+(i>=2);
   int d=4;for(int j=0;j<4;j++)d-=(m>>(4*j+i))&1;code+=d*pow5[i];}
  if(ok)blocks[code].push_back(m);
 }
 int total=0;U wsum=0;
 for(int h=0;h<65536;h++)if(pc(h)==6){
  int rc=0,cc=0;U fixed=0x2010;
  for(int i=0;i<4;i++){int z=(h>>(4*i))&15;rc+=pc(z)*pow5[i];fixed|=(U)z<<(32+8*i);
   for(int j=0;j<4;j++)cc+=((z>>j)&1)*pow5[j];}
  for(int t:blocks[cc]){U a=fixed;for(int i=0;i<4;i++)a|=U((t>>(4*i))&15)<<(8*i);
   for(int b:blocks[rc]){U m=a;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(b>>(4*j+i)&1)m|=U(1)<<(36+8*i+j);
    total++;U o[64]={m};bool least=true;int stab=1;
    for(int d=0;d<6&&least;d++)for(int i=0;i<(1<<d);i++){
     U s=o[(1<<d)+i]=gen(o[i],d);if(s<m){least=false;break;}stab+=s==m;}
    if(least){rep.push_back(m);wt.push_back(64/stab);qs.push_back(query(m));wsum+=64/stab;}
   }
  }
 }
 assert(total==3290976&&wsum==(U)total&&rep.size()==72527);
}
inline void meet(const U*tab,const Queries&q,U*out){
 const U *a=tab+q[0]*B,*b=tab+q[1]*B,*c=tab+q[2]*B,*d=tab+q[3]*B,*e=tab+q[4]*B,*f=tab+q[5]*B;
 for(int i=0;i<B;i++)out[i]=a[i]&b[i]&c[i]&d[i]&e[i]&f[i];
}
bool example=false;
U tile(int x,int y,const U*A,const U*Brev){
 alignas(64) U f[B][B],r[B];int off=x*B,oy=y*B;
 for(int i=0;i<B;i++)meet(Brev,qs[off+i],f[i]);
 U sum=0;
 for(int j=0;j<B;j++){
  meet(A,qs[oy+j],r);U s=0;
  for(int i=0;i<B;i++)s+=wt[off+i]*__builtin_popcountll(r[i]&f[i][j]);
  sum+=wt[oy+j]*s;
  if(!example&&s&&wt[oy+j])for(int i=0;i<B;i++)if(wt[off+i]&&(r[i]&f[i][j])){
   int g=__builtin_ctzll(r[i]&f[i][j]);
   U m=rep[off+i],n=act(rep[oy+j],g,true);
   for(int q:query(m))assert(direct(n,triple[q/K],triple[q%K]));
   for(int q:query(n))assert(direct(m,triple[q/K],triple[q%K]));
   printf("first pair passing 12 (row 0 in least-significant byte): %016llx %016llx\n",
          (unsigned long long)m,(unsigned long long)n);example=true;break;
  }
 }
 return sum*(x==y?1:2);
}
int main(){
 setvbuf(stdout,nullptr,_IOLBF,0);init();prep();int N=rep.size(),nt=(N+B-1)/B;
 wt.resize(nt*B);qs.resize(nt*B);
 vector<U> compact((size_t)nt*nr*B);
 for(int i=0;i<N;i++)pack(rep[i],compact.data()+(size_t)(i/B)*nr*B+i%B);
 vector<U>A((size_t)H*Q*B),R(Q*B);
 for(int t:{0,nt/2,nt-1})for(bool rev:{false,true}){
  expand(compact.data()+(size_t)t*nr*B,R.data(),rev);
  for(int j:{0,13,31})if(t*B+j<N)for(int g=0;g<64;g++){
   U a=act(rep[t*B+j],g,rev);for(int q=0;q<Q;q++)assert(((R[q*B+j]>>g)&1)==direct(a,triple[q/K],triple[q%K]));
  }
 }
 printf("orbits %d, rectangle orbits %d, tiles %d, both orientations checked\n",N,nr,nt);
 U sum=0;
 for(int s=0;s<nt;s+=H){
  int end=min(nt,s+H);
  for(int x=s;x<end;x++)expand(compact.data()+(size_t)x*nr*B,A.data()+(size_t)(x-s)*Q*B,false);
  for(int y=0;y<end;y++){
   expand(compact.data()+(size_t)y*nr*B,R.data(),true);
   for(int x=max(y,s);x<end;x++)sum+=tile(x,y,A.data()+(size_t)(x-s)*Q*B,R.data());
  }
  assert(sum%64==0);
  if(s%(4*H)==0||end==nt)printf("through tile %d: %llu labeled ordered local survivors\n",end,(unsigned long long)(sum/64));
 }
}
'''
with TemporaryDirectory(prefix="pairmatch-") as tmp:
    p=Path(tmp)
    (p/"s.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-march=native","s.cpp","-o","s"],cwd=p,check=True)
    subprocess.run(["./s"],cwd=p,check=True,timeout=277)
```
