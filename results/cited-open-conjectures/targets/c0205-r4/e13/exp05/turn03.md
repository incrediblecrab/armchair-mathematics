```python
from pathlib import Path
import subprocess, shutil

p = Path("/tmp/two8-py_g2p42")
(p/"local.hpp").write_text(r'''
#include "base.hpp"
constexpr int B=128, K=56, Q=K*K;
int triple[K],idx[256],mate[]={3,5,4,0,2,1};
int stepq[Q][6],rootq[Q],parentq[Q],dimq[Q],orderq[Q],image[Q][64],nroot=0;
U selectcol[3][256],lo[6],exchangeMask[6][6];
void initlocal(){
 int n=0;for(int x=0;x<256;x++)if(pc(x)==3){triple[n]=x;idx[x]=n++;}
 assert(n==K);
 for(int j=0;j<K;j++){
  int x=triple[j];for(int h=0;h<3;h++,x&=x-1)
   for(int m=0;m<256;m++)if(m&(x&-x))selectcol[h][m]|=U(1)<<j;
 }
 for(int i=0;i<64;i++)for(int d=0;d<6;d++){
  if(!(i>>d&1))lo[d]|=U(1)<<i;
  for(int e=d+1;e<6;e++)if((i>>d&1)&&!(i>>e&1))exchangeMask[d][e]|=U(1)<<i;
 }
 int rd[]={0,2,-1,4,6,-1},cd[]={4,-1,6,0,-1,2};
 auto sw=[](int x,int i){if(i<0)return x;int b=((x>>i)^(x>>(i+1)))&1;return x^(b<<i)^(b<<(i+1));};
 for(int q=0;q<Q;q++)for(int d=0;d<6;d++)
  stepq[q][d]=K*idx[sw(triple[q/K],rd[d])]+idx[sw(triple[q%K],cd[d])];
 fill(rootq,rootq+Q,-1);int used=0;
 for(int q=0;q<Q;q++)if(rootq[q]<0){
  int c=nroot++;image[c][0]=q;rootq[q]=c;parentq[q]=-1;orderq[used++]=q;
  for(int d=0;d<6;d++)for(int g=0;g<(1<<d);g++){
   int h=image[c][g],z=stepq[h][d];image[c][g+(1<<d)]=z;
   if(rootq[z]<0){rootq[z]=c;parentq[z]=h;dimq[z]=d;orderq[used++]=z;}
   assert(rootq[z]==c);
  }
 }assert(used==Q);
}
inline U bitflip(U x,int d){
 int s=1<<d;return ((x&lo[d])<<s)|((x>>s)&lo[d]);
}
inline U exch(U x,int d,int e){int s=(1<<e)-(1<<d);U t=(x^(x>>s))&exchangeMask[d][e];return x^t^(t<<s);}
inline U revbits(U x){return exch(exch(exch(x,0,3),1,5),2,4);}
bool direct(U r,int I,int J){
 for(int a=I;a;a&=a-1)for(int b=I^(a&-a);b;b&=b-1){
  int k=I^(a&-a)^(b&-b),j0=J&-J,j1=(J^j0)&-(J^j0),j2=J^j0^j1;
  if((row(r,lb(a))&j0)&&(row(r,lb(b))&j1)&&(row(r,lb(k))&j2))return false;
 }return true;
}
void packone(U a,U*dst){
 U good[K];for(int i=0;i<K;i++){
  int I=triple[i],x=row(a,lb(I));I&=I-1;int y=row(a,lb(I));I&=I-1;int z=row(a,lb(I));
  U hit=0;for(int j=0;j<3;j++){
   int k=(j+1)%3,l=(j+2)%3;
   hit|=selectcol[j][x]&((selectcol[k][y]&selectcol[l][z])|(selectcol[l][y]&selectcol[k][z]));
  }good[i]=~hit;
 }
 for(int c=0;c<nroot;c++){
  U w=0;for(int g=0;g<64;g++){int q=image[c][g];w|=((good[q/K]>>(q%K))&1)<<g;}dst[c*B]=w;
 }
}
void expand(const U*src,U*dst,bool rev,int count=B){
 for(int t=0;t<Q;t++){int q=orderq[t],par=parentq[q];U*out=dst+q*B;
  if(par<0){const U*in=src+rootq[q]*B;
   if(rev)for(int j=0;j<count;j++)out[j]=revbits(in[j]);else memcpy(out,in,sizeof(U)*count);
  }else{
   const U*in=dst+par*B;int d=rev?mate[dimq[q]]:dimq[q];
   for(int j=0;j<count;j++)out[j]=bitflip(in[j],d);
  }
 }
}
struct Queries{int q[6];};
Queries queries(U a){Queries r;int n=0;for(auto e:edges(a)){assert(pc(e.I)==3&&pc(e.J)==3);r.q[n++]=idx[e.I]*K+idx[e.J];}return r;}
''')
(p/"pack.cpp").write_text(r'''
#include "local.hpp"
int main(){
 initlocal();auto reps=load<Rep>("reps");int N=reps.size(),nt=(N+B-1)/B;
 vector<U>buf(nroot*B),tab(Q*B);ofstream f("packed",ios::binary);
 vector<Queries>qs;U checks=0;
 for(int t=0;t<nt;t++){
  fill(buf.begin(),buf.end(),0);
  for(int j=0;j<B&&t*B+j<N;j++){U a=reps[t*B+j].a;packone(a,buf.data()+j);qs.push_back(queries(a));}
  f.write((char*)buf.data(),buf.size()*8);
  if(t%83==0||t+1==nt)for(bool rev:{false,true}){
   expand(buf.data(),tab.data(),rev);
   for(int j:{0,13,71})if(t*B+j<N)for(int g=0;g<64;g++){
    U a=reps[t*B+j].a;for(int d=0;d<6;d++)if(g>>d&1)a=gen(a,rev?mate[d]:d);
    for(int q=0;q<Q;q++){
     assert(((tab[q*B+j]>>g)&1)==direct(a,triple[q/K],triple[q%K]));checks++;
    }
   }
  }
 }
 f.close();assert(f);save("queries",qs);
 cout<<"representatives "<<N<<" tiles "<<nt<<" rectangle orbits "<<nroot
     <<" packed bytes "<<(U)nt*buf.size()*8<<" direct orientation/rectangle checks "<<checks<<endl;
}
''')
cc = shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-std=c++17","-O3","-march=native","pack.cpp","-o","pack"],cwd=p,check=True)
subprocess.run(["./pack"],cwd=p,check=True,timeout=240)
```
