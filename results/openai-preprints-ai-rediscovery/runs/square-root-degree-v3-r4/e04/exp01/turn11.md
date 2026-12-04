```python
import subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
using U=uint32_t;
using I=int64_t;
struct Tr {
  unsigned short lo[256]{},hi[256]{},flip;
  int operator()(int f)const{return lo[f&255]^hi[f>>8]^flip;}
};
vector<Tr> T;
vector<int> stab[65536],bytop[17];
int canon[65536];
vector<U> catalog(){
  array<int,4> p{0,1,2,3};
  do for(int z=0;z<16;z++)for(int neg:{0,65535}){
    Tr t; t.flip=neg;
    for(int x=0;x<16;x++){
      int y=z;for(int i=0;i<4;i++)if(x>>i&1)y^=1<<p[i];
      for(int a=0;a<256;a++)if(a>>(x%8)&1)
        (x<8?t.lo:t.hi)[a]|=1<<y;
    }
    T.push_back(t);
  }while(next_permutation(p.begin(),p.end()));
  for(int f=0;f<65536;f++){
    canon[f]=65536;
    for(int i=0;i<int(T.size());i++){
      int v=T[i](f);
      if(v<canon[f]){canon[f]=v;stab[f].clear();}
      if(v==canon[f])stab[f].push_back(i);
    }
    bytop[8+__builtin_popcount(f&0x9669)-__builtin_popcount(f&0x6996)].push_back(f);
  }
  vector<U> G;
  for(const auto& B:bytop)for(int g:B)if(canon[g]==g)for(int h:B){
    U m=g|(U(h)<<16);
    bool ok=true;
    for(int i=4;i>=0&&ok;i--){
      int a=0,b=0,k=1<<i;
      for(int x=0;x<16;x++){
        int y=(x&(k-1))+((x&~(k-1))<<1);
        a|=((m>>y)&1)<<x;b|=((m>>(y+k))&1)<<x;
      }
      for(int j=0;j<2&&ok;j++,swap(a,b)){
        if(canon[a]<g)ok=false;
        if(canon[a]==g)for(int t:stab[a])if(T[t](b)<h){ok=false;break;}
      }
    }
    if(ok)G.push_back(m);
  }
  return G;
}
struct Gate {U f;vector<int>S;};
vector<Gate> gates(){
  auto G=catalog(); int counts[6]{},ess[6]{};
  vector<Gate> out;
  for(U f:G){
    int a[32],deg=0,used=0;
    for(int i=0;i<32;i++)a[i]=(f>>i)&1;
    for(int k=1;k<32;k*=2)for(int i=0;i<32;i++)if(!(i&k)){
      int x=a[i],y=a[i+k];a[i]=x+y;a[i+k]=x-y;
    }
    vector<int>S;
    for(int s=1;s<32;s++)if(a[s]){
      used|=s;deg=max(deg,__builtin_popcount(unsigned(s)));
      bool ok=true;
      for(int t=s+1;t<32;t++)if((s&t)==s&&a[t])ok=false;
      if(ok)S.push_back(s);
    }
    counts[deg]++;
    if(used==31){ess[deg]++;if(deg==4)out.push_back({f,S});}
  }
  printf("five-bit NPN classes by exact degree, total/essential:");
  for(int i=0;i<=5;i++)printf(" %d/%d",counts[i],ess[i]);puts("");fflush(stdout);
  return out;
}
struct Point {int t[5],r0[5];};
void screen(const vector<Gate>&G,int D){
  int w8[]={0,5,10,14,16,14,10,5};
  int W[8]{},u[8]{},l[8]{},K=D-1,N=1,den=D*D*D*D;
  for(int a=1;a<D;a++){
    W[a]=w8[8*a/D];l[a]=int(sqrt(W[a]*1e10));
    while(I(l[a])*l[a]>I(W[a])*10000000000LL)l[a]--;
    while(I(l[a]+1)*(l[a]+1)<=I(W[a])*10000000000LL)l[a]++;
    u[a]=l[a]+(I(l[a])*l[a]<I(W[a])*10000000000LL);
  }
  for(int i=0;i<5;i++)N*=K;
  vector<Point> P(N);
  for(int r=0;r<N;r++){
    int k=1;
    for(int i=0;i<5;i++,k*=K){int a=r/k%K;P[r].t[i]=a+1;P[r].r0[i]=r-a*k;}
  }
  vector<int> Q(N),H(N);
  I qual=0,cu=0,cl=0,uniform=0,selector=0,univ=0;double worst=0;
  U mf=0;int mr=0,mj=0;array<int,5> md{};
  for(const Gate&g:G){
    int inc[5]{};
    for(int s:g.S)for(int i=0;i<5;i++)inc[i]+=(s>>i)&1;
    int L=1;for(int v:inc)L=lcm(L,v);
    int coef[5];for(int i=0;i<5;i++)coef[i]=int(g.S.size())*L/inc[i];
    for(int i=0;i<32;i++)Q[i]=(g.f>>i)&1;
    int k=1;
    for(int i=0;i<5;i++){
      for(int b=0;b<(1<<(4-i));b++)for(int j=0;j<k;j++){
        int x=Q[2*b*k+j],y=Q[(2*b+1)*k+j];
        for(int a=1;a<D;a++)H[(b*K+a-1)*k+j]=D*x+a*(y-x);
      }
      Q.swap(H);k*=K;
    }
    for(int r=0;r<N;r++){
      if(Q[r]%den||Q[r]==0||Q[r]==D*den)continue;
      qual++; auto &p=P[r];int j=Q[r]/den;
      I hi=0,lo=0,cost=0;int sum=0;bool same=true;
      array<int,5>d;I X[5];
      for(int i=0,k=1;i<5;i++,k*=K){
        int a=p.t[i];d[i]=abs(Q[p.r0[i]+k]-Q[p.r0[i]]);
        X[i]=I(W[a])*d[i]*d[i];cost+=coef[i]*X[i];sum+=d[i];
        if(d[i]&&W[a]!=W[j])same=false;
        hi+=I(u[a])*d[i];lo+=I(l[a])*d[i];
      }
      I V=I(W[j])*den*den;
      cu+=(hi<=2LL*den*l[j]);cl+=(lo>2LL*den*u[j]);
      if(cost<=V*L){uniform++;continue;}
      if(same&&sum<=den){selector++;continue;}
      univ++;
      double v=0;
      for(int i=0;i<5;i++)v+=sqrt(double(X[i]));
      v=v*v/(4*V);
      if(v>worst){worst=v;mf=g.f;mr=r;mj=j;md=d;}
    }
  }
  printf("D=%d qualifying=%lld common-upper=%lld strict-common-fail=%lld "
         "independent uniform=%lld selector-after-uniform=%lld independent residual=%lld\n",
         D,(long long)qual,(long long)cu,(long long)cl,(long long)uniform,
         (long long)selector,(long long)univ);
  if(univ){
    printf("highest common squared score among residuals %.12f mask=%08x p=",worst,mf);
    for(int a:P[mr].t)printf("%d ",a);printf("j=%d unsigned numerators=",mj);
    for(int a:md)printf("%d ",a);puts("");
  }
  fflush(stdout);
}
int main(){auto G=gates();screen(G,4);screen(G,8);}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"q5.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"q5.cpp"),"-o",str(p/"q5")],check=True)
    subprocess.run([str(p/"q5")],check=True)
```
