```python
# Use the actual Gaussian potential I(p)=phi(Phi^{-1}(p)), not just a
# fitted table. This lets a finite screen coexist with full-support gates
# of ANY arity and ANY bias. There is also a support-only shortcut:
#
# Join two inputs when a supported monomial contains both. On the active
# inputs suppose every clique is contained in a supported monomial and
# the graph is perfect. Normalize max_S sum_{i in S} w_i=1. The clique
# inequalities imply that w on the active inputs belongs to the stable-set
# polytope. Choose a random stable set A with P(i in A)=w_i. In L²(A) set
# h=1, u_i=1_{i in A}/sqrt(w_i); adjacent u_i are orthogonal. Use fresh
# orthogonal directions for inactive and zero-weight coordinates.
# Threshold standard Gaussian projections in the u_i directions to realize
# the input biases. Every supported monomial still has independent inputs,
# so the output probability is q, also after shifting the Gaussian along h.
# Orient each u_i to align the sign of its partial. Differentiating gives
# sum_i sqrt(w_i) I(p_i)|partial_i q|. This is the projection of the
# Gaussian centroid of the output event, at most I(q) by upper-tail
# rearrangement. Thus these rows need NO numerical estimates. In particular
# this covers a single full support. For at most five vertices the only
# imperfect graph is C5.
#
# Screen the remaining five-input quartics at eighth inputs and outputs,
# allowing independent degree weights at every input. Use certified
# rational intervals for the normalized Gaussian potential.
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import tempfile, subprocess

def atan_bound(d, n):
    return sum(F((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(n+1))

pi_lo = 16*atan_bound(5,15)-4*atan_bound(239,4)
pi_hi = 16*atan_bound(5,16)-4*atan_bound(239,5)
c0,c1 = F(2506628274,10**9),F(2506628275,10**9)
assert c0*c0 < 2*pi_lo < 2*pi_hi < c1*c1

def tay(x,k,integral=False):
    return sum((-x*x/2)**j / factorial(j) *
               (x/(2*j+1) if integral else 1) for j in range(k+1))

def gauss(b):
    if b==4: return 100000,100000
    low,high=F(0),F(2)
    target=F(4-b,8)
    assert tay(high,19,True)>c1*target
    for _ in range(34):
        m=(low+high)/2
        if tay(m,19,True)>c1*target: high=m
        elif tay(m,18,True)<c0*target: low=m
        else: break
    a=100000*tay(high,19)
    b=100000*tay(low,18)
    return a.numerator//a.denominator, -((-b.numerator)//b.denominator)

bounds=[gauss(i) for i in range(1,5)]
assert max(b-a for a,b in bounds)<=2
print("certified normalized I(i/8), on /100000:",bounds,flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint32_t;
using I=int64_t;
using B=__int128_t;
struct Tr {
  unsigned short lo[256]{},hi[256]{},flip;
  int operator()(int f)const{return lo[f&255]^hi[f>>8]^flip;}
};
vector<Tr>T;
vector<int>stab[65536],bytop[17];int canon[65536];
vector<U>catalog(){
  array<int,4>p{0,1,2,3};
  do for(int z=0;z<16;z++)for(int neg:{0,65535}){
    Tr t;t.flip=neg;
    for(int x=0;x<16;x++){
      int y=z;for(int i=0;i<4;i++)if(x>>i&1)y^=1<<p[i];
      for(int a=0;a<256;a++)if(a>>(x%8)&1)(x<8?t.lo:t.hi)[a]|=1<<y;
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
  vector<U>G;
  for(const auto&A:bytop)for(int g:A)if(canon[g]==g)for(int h:A){
    U m=g|(U(h)<<16);bool ok=true;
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
struct Point{int t[5],base[5];};
struct Stats{int cores=0,globalGraph=0;I total=0,graph=0,maxcoord=0,uniform=0,adaptive=0,fail=0,unknown=0;};
int main(){
 int lo[8]{},hi[8]{};
 for(int i=1;i<=4;i++){
   if(scanf("%d%d",&lo[i],&hi[i])!=2)return 1;
   lo[8-i]=lo[i];hi[8-i]=hi[i];
 }
 auto G=catalog();
 const int N=16807,den=4096;
 vector<Point>P(N);vector<int>Q(N),H(N);Stats st[5];
 for(int r=0;r<N;r++)for(int i=0,k=1;i<5;i++,k*=7){
   int b=r/k%7;P[r].t[i]=b+1;P[r].base[i]=r-b*k;
 }
 int examples=0;
 for(U m:G){
   int wal[32],deg=0,used=0;
   for(int x=0;x<32;x++)wal[x]=Q[x]=(m>>x)&1;
   for(int k=1;k<32;k*=2)for(int x=0;x<32;x++)if(!(x&k)){
     int a=wal[x],b=wal[x+k];wal[x]=a+b;wal[x+k]=a-b;
   }
   vector<int>S;int adj[5]{},inc[5]{};bool covered[32]{};
   for(int s=1;s<32;s++)if(wal[s]){
     used|=s;deg=max(deg,__builtin_popcount(s));bool mx=true;
     for(int t=s+1;t<32;t++)if((t&s)==s&&wal[t])mx=false;
     if(!mx)continue;
     S.push_back(s);
     for(int z=s;z;z=(z-1)&s)covered[z]=true;
     for(int i=0;i<5;i++)if(s>>i&1){adj[i]|=s^(1<<i);inc[i]++;}
   }
   if(used!=31)continue;
   if(deg>4)return 2;
   auto &stt=st[deg];stt.cores++;
   bool good[32];good[0]=true;
   for(int a=1;a<32;a++){
     bool clique=true,c5=(a==31);
     for(int i=0;i<5;i++)if(a>>i&1){
       clique&=((adj[i]&a)==(a^(1<<i)));
       c5&=(__builtin_popcount(adj[i]&a)==2);
     }
     good[a]=!c5&&(!clique||covered[a]);
     for(int z=a;z;z&=z-1)good[a]&=good[a^(z&-z)];
   }
   if(good[31])stt.globalGraph++;
   for(int i=0,k=1;i<5;i++,k*=7){
     for(int b=0;b<(1<<(4-i));b++)for(int j=0;j<k;j++){
       int x=Q[2*b*k+j],y=Q[(2*b+1)*k+j];
       for(int a=1;a<8;a++)H[(b*7+a-1)*k+j]=8*x+a*(y-x);
     }
     Q.swap(H);
   }
   for(int r=0;r<N;r++){
     if(Q[r]%den||Q[r]==0||Q[r]==8*den)continue;
     stt.total++;
     if(good[31]){stt.graph++;continue;}
     auto &p=P[r];int j=Q[r]/den,active=0,d[5];I a[5],b[5],X[5],sum=0;
     for(int i=0,k=1;i<5;i++,k*=7){
       d[i]=abs(Q[p.base[i]+k]-Q[p.base[i]]);
       if(d[i])active|=1<<i;
     }
     if(good[active]){stt.graph++;continue;}
     I base=I(lo[j])*den,baseHi=I(hi[j])*den,V=base*base;
     for(int i=0;i<5;i++){
       int t=p.t[i];bool same=(t==j||t+j==8);
       a[i]=I(d[i])*(same?lo[j]:hi[t]);b[i]=I(d[i])*(same?hi[j]:lo[t]);
       X[i]=a[i]*a[i];sum+=a[i];
     }
     if(sum<=base){stt.maxcoord++;continue;}
     auto upper=[&](const int*u,int k){
       B z=0;
       for(int i=0;i<5;i++)if(X[i]){
         if(!u[i])return false;
         z+=(B(k)*X[i]+u[i]-1)/u[i];
       }
       return z<=V;
     };
     int h=S.size();
     if(upper(inc,h)){stt.uniform++;continue;}
     double y[32];for(int l=0;l<h;l++)y[l]=1./h;
     bool done=false;
     for(int it=0;it<=256&&!done;it++){
       double u[5]{},v[5]{},top=0;
       for(int l=0;l<h;l++)for(int z=S[l];z;z&=z-1)u[__builtin_ctz(z)]+=y[l];
       for(int i=0;i<5;i++){v[i]=a[i]/max(1e-100,u[i]);top=max(top,v[i]);}
       if((it&(it-1))==0){
         int cnt[5]{},k=0,rr[5];I num=0,cost=0;
         for(int l=0;l<h;l++){
           int c=lround(y[l]*(1<<21));k+=c;
           for(int z=S[l];z;z&=z-1)cnt[__builtin_ctz(z)]+=c;
         }
         if(upper(cnt,k)){stt.adaptive++;done=true;break;}
         for(int i=0;i<5;i++){rr[i]=lround(8192*v[i]/top);num+=b[i]*rr[i];}
         for(int s:S){
           I t=0;for(int z=s;z;z&=z-1){int h=rr[__builtin_ctz(z)];t+=h*h;}
           cost=max(cost,t);
         }
         if(B(num)*num>B(baseHi)*baseHi*cost){
           stt.fail++;done=true;
           if(examples++<5){
             printf("strict lower: %08x -> %d inputs",m,j);for(int t:p.t)printf(" %d",t);
             printf(" d/4096");for(int x:d)printf(" %d",x);
             printf(" sqrt weights");for(int x:rr)printf(" %d",x);puts("");
           }
           break;
         }
       }
       double norm=0;
       for(int l=0;l<h;l++){
         double a=0;for(int z=S[l];z;z&=z-1){double b=v[__builtin_ctz(z)];a+=b*b;}
         y[l]*=sqrt(a);norm+=y[l];
       }
       for(int l=0;l<h;l++)y[l]/=norm;
     }
     if(!done)stt.unknown++;
   }
 }
 for(int d=0;d<=4;d++)if(st[d].cores){
   auto s=st[d];
   if(s.total!=s.graph+s.maxcoord+s.uniform+s.adaptive+s.fail+s.unknown)return 3;
   printf("essential degree %d: cores %d universalGraph %d; qualifying %lld graph %lld maxcoord %lld uniform %lld adaptive %lld strictLower %lld unknown %lld\n",
    d,s.cores,s.globalGraph,(long long)s.total,(long long)s.graph,(long long)s.maxcoord,
    (long long)s.uniform,(long long)s.adaptive,(long long)s.fail,(long long)s.unknown);
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"five.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"five.cpp"),"-o",str(path/"five")],check=True)
    subprocess.run([str(path/"five")],input=" ".join(str(a) for pair in bounds for a in pair),
                   text=True,check=True)
```
