```python
from pathlib import Path
from tempfile import mkdtemp
from math import gcd, isqrt
from sympy import integer_nthroot
from subprocess import run
from shutil import which
import time

# Keep the compiled tranche runner separate from any pre-existing files.
work = Path(mkdtemp(prefix="eleven-factor-"))
print("runner directory:", work, flush=True)
caps = [3966268359577338073, 8703324448012931]
# Seven true roots agree modulo bw. Their 21 differences have product
# >= b^21 w^21 (P/w)^9 (each other sign column has >=9 agreeing pairs).
# For roots in an interval of width X, the j-step differences have sum
# <= jX. AM-GM for j=1,2,3 improves the trivial bound X^21.
num, den = 2**5*3**4, 6**6*5**5*4**4
wcap = [int(integer_nthroot(num**2*69**21*P**3//(den**2*k**21),24)[0])
        for k,P in enumerate(caps,1)]
print("Vandermonde heaviest-weight caps:", wcap, flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using I=long long; using U=unsigned long long; using B=__int128_t;
const I cap[]={0,3966268359577338073LL,8703324448012931LL};
const I top[3][6]={{},{125681,8219628,384837156,14011088105LL,414462423151LL,10159633649440LL},
 {21869,793988,21637962,475072355,8726390047LL,136386877495LL}};
const int lim=400000;
int sp[lim+1],np[lim+1],W,T,F,small2;
I calls=0,alegs=0,ctests=0,integral=0,seeds=0;
struct Row{I a; int e,g;};
struct Fac{int p,e;};
struct Factors{
  Fac f[32];int n=0;
  void add(int v,int exp=1){
    assert(v>0 && v<=lim);
    while(v>1){
      int p=sp[v],e=0;
      do{v/=p;++e;}while(v%p==0);
      if(p>W||T%p==0||W%p==0)continue;
      int i=0;while(i<n&&f[i].p!=p)++i;
      if(i==n)f[n++]={p,0};
      f[i].e+=e*exp;
    }
  }
  template<class Fn> void divs(int i,I val,int e,int lo,int hi,I mx,
                                int v1,int v2,int big,Fn& fn){
    if(e+n-i<lo)return;
    if(i==n||e==hi){if(e>=lo)fn(val,e,v1,v2,big);return;}
    divs(i+1,val,e,lo,hi,mx,v1,v2,big,fn);
    I pw=1;
    for(int j=1;j<=f[i].e;++j){
      pw*=f[i].p;if(pw>W||val>mx/pw)break;
      int a=min<int>(v1,pw),b=min<int>(v2,max<int>(v1,pw));
      divs(i+1,val*pw,e+1,lo,hi,mx,a,b,max<int>(big,pw),fn);
    }
  }
};
int main(int argc,char**argv){
  for(int p=2;p<=lim;++p)if(!sp[p])
    for(int j=p;j<=lim;j+=p){if(!sp[j])sp[j]=p;++np[j];}
  int low=atoi(argv[1]),high=atoi(argv[2]);
  for(int k=1;k<=2;++k)for(T=low;T<=high;++T){
    F=np[T]; if(F>2||T>(k==1?7655:1656)||(k==2&&T%2==0))continue;
    int a=1,b=1;
    if(F==2){int p=sp[T],x=T;while(x%p==0){a*=p;x/=p;} b=x;if(a>b)swap(a,b);}
    small2=b;
    I t=T,c=1;while(c*c<t)++c;
    array<I,6> lower= F==2?array<I,6>{1,t,t*b,t*b*b,t*b*b*b,t*t*b*b}:
                  array<I,6>{1,t,t*c,t*c*c,t*c*c*c,t*t*t};
    I hi=min<I>({138*t/k,atoi(argv[2+k]),cap[k]/(1155*t*t*t)});
    for(int s=0;s<6;++s)hi=min(hi,top[k][s]/lower[s]);
    for(W=max(31,T);W<=hi;++W){
      if(np[W]!=1||gcd(W,T)!=1||(k==2&&W%2==0))continue;
      int end=138*T/(k*W);
      for(int j=1;j<=end;++j){
        int J=k*j*W;
        vector<Row> ar;
        for(int g=1;g<=69;++g){
          int d=abs(T*g-J);
          if(!d)continue;
          Factors ff;ff.add(d);ff.add(T*g+J);
          auto get=[&](I A,int e,int u,int v,int big){
            if(T>1){
              if(F==2){if(e!=3||u<b||big<T)return;}
              else if(e==3){if(u<T)return;}
              else if(e!=4||I(u)*v<T)return;
            }
            ar.push_back({A,e,g});
          };
          ff.divs(0,1,0,T==1?0:3,5-F,cap[k]/(1155LL*W*T),1000000,1000000,0,get);
        }
        ++calls;alegs+=ar.size();
        if(ar.empty())continue;
        int emin=6,emax=0; I amin=cap[k];
        for(auto r:ar){emin=min(emin,r.e);emax=max(emax,r.e);amin=min(amin,r.a);}
        for(int n=1;n<=min(69/k,j);++n)if(j%n==0&&gcd(n,T)==1){
          int m=j/n;
          for(int l=1;l<=69/(k*n);++l){
            if(gcd(l,W)!=1)continue;
            int d=abs(T*l-m*W);if(!d)continue;
            // D=b*n*w*C, complementary sum=b*l*A*t. At C, after
            // multiplying the two root squares by (2*k*m/b)^2,
            // C divides m^2*((t*l)^2-(m*w)^2); gcd(C,k*A)=1.
            Factors ff;ff.add(d);ff.add(T*l+m*W);ff.add(m,2);
            auto chk=[&](I C,int ec,int,int,int){
              if(gcd<I>(C,l)!=1)return;
              // S>D for the true difference.
              I athresh=I(n)*W*C/(l*T);
              for(auto r:ar){
                int nf=1+F+ec+r.e;
                if(nf!=10&&nf!=11)continue;
                I A=r.a;if(A<=athresh||gcd<I>(A,n)!=1)continue;
                B P=B(W)*T*C*A;if(P>cap[k])continue;
                if((nf==10&&!(P&1))||(nf==11&&k!=1))continue;
                if(gcd(A,C)!=1)continue;
                int bb=(nf==10||!(P&1))?2:1;
                B q=P*bb*bb/k,D=B(bb)*n*W*C,z=B(bb)*m*W*A;
                B S=B(bb)*l*A*T,vg=B(r.g)*q;
                if(vg%z)continue;
                B V=vg/z;
                ++ctests;
                if(((S-D)|(V-z))&1)continue;
                B x=(S-D)/2,y=(S+D)/2,u=(V>=z?V-z:z-V)/2,vv=(V+z)/2;
                if(!u||gcd(U(x%q),U(q))!=1||gcd(U(u%q),U(q))!=1)continue;
                ++integral;
                if(vv>y+40000000000LL)continue;
                B mn=min(x,u),mx=max(y,vv);
                if((mx-mn)*(mx+mn)>69*q||(x*x-u*u)%q)continue;
                ++seeds;
                printf("S %llu %llu %llu %llu %llu\n",U(q),U(x),U(y),U(u),U(vv));
              }
            };
            ff.divs(0,1,0,max(4,9-F-emax),10-F-emin,cap[k]/(W*I(T)*amin),
                    1000000,1000000,0,chk);
          }
        }
      }
    }
  }
  printf("COUNTS %lld %lld %lld %lld %lld\n",calls,alegs,ctests,integral,seeds);
}
'''
# Avoid overflow in a bound before division (C itself always fits int64).
src = src.replace('I athresh=I(n)*W*C/(l*T);','B athresh=B(n)*W*C/(l*T);')
(work/'run.cpp').write_text(src)
cc = which('g++') or which('clang++')
assert cc, "no C++ compiler found"
run([cc,'-O3','-std=c++17',str(work/'run.cpp'),'-o',str(work/'sieve')],check=True)
(work/'wcaps').write_text(' '.join(map(str,wcap)))
start=time.monotonic()
res=run([str(work/'sieve'),'1','32',*map(str,wcap)],capture_output=True,text=True,check=True)
wins=windows=0
best=None
for line in res.stdout.splitlines():
    if not line.startswith('S '):
        print(line)
        continue
    q,*rr=map(int,line.split()[1:])
    sq=sorted(x*x for x in rr)
    for j in range(70-(sq[-1]-sq[0])//q):
        a=sq[0]-j*q
        ix=[i for i in range(70) if (s:=a+i*q)>=0 and isqrt(s)**2==s]
        windows+=1
        if best is None or len(ix)>best[0]: best=(len(ix),a,q,ix)
        if len(ix)>=14: wins+=1;print("WIN",a,q,ix)
print("t=1..32; windows with multiplicity, wins, best:",windows,wins,best)
print("elapsed seconds:",round(time.monotonic()-start,2))
```
