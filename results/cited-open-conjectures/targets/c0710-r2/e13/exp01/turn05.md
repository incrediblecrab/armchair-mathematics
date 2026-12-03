```python
from math import isqrt
from pathlib import Path
from shutil import which
from subprocess import run, PIPE, TimeoutExpired
from tempfile import TemporaryDirectory
from sympy import integer_nthroot

# Four of the 14 positive roots agree on the two heaviest signs.
# Write U for the product of those weights. Each remaining sign agrees
# on at least two of the six pairs, so their difference product is
# >= b^6 U^4 P^2. In an interval of width X the product is at most
# X^6/sqrt(3125): scale the endpoints to 0,1 and let s be the middle
# gap. The product is <= s*(1-s^2)^2/16, whose square is <= 1/3125
# by AM-GM on s^2 and four copies of (1-s^2)/4.
# Since X^2 <= 69*b^2*P/kappa, U^8 <= 69^6*P^2/(3125*kappa^6).
Pcap = [3966268359577338073, 8703324448012931]
Ucap = [int(integer_nthroot(69**6*p*p//(3125*k**6), 8)[0])
        for k,p in enumerate(Pcap,1)]
# w*t <= U even for a double omission, since d5 >= t.
last = isqrt(max(Ucap))
print("two-heaviest product caps:", Ucap, "last possible t:", last, flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using I=long long; using B=__int128_t; using U=unsigned long long;
const I cap[]={0,3966268359577338073LL,8703324448012931LL};
const I top[3][6]={{},{125681,8219628,384837156,14011088105LL,414462423151LL,10159633649440LL},
 {21869,793988,21637962,475072355,8726390047LL,136386877495LL}};
const int M=400000;
int sp[M+1],omega[M+1],W,T,other;
struct Factors{
  int p[32],e[32],sz=0;
  void add(int v,int mul=1){
    assert(v>0&&v<=M);
    while(v>1){
      int a=sp[v],h=0; do{v/=a;++h;}while(v%a==0);
      if(a>other||W%a==0||T%a==0)continue;
      int i=0;while(i<sz&&p[i]!=a)++i;
      if(i==sz){p[sz]=a;e[sz++]=0;} e[i]+=h*mul;
    }
  }
  template<class Fn> void visit(int i,I val,int cnt,int lo,int hi,I mx,
                                 int a,int b,int big,Fn& fn){
    if(cnt+sz-i<lo)return;
    if(i==sz||cnt==hi){if(cnt>=lo)fn(val,cnt,a,b,big);return;}
    visit(i+1,val,cnt,lo,hi,mx,a,b,big,fn);
    I pw=1;
    for(int h=1;h<=e[i];++h){
      pw*=p[i];if(pw>other||val>mx/pw)break;
      int d=pw;
      visit(i+1,val*pw,cnt+1,lo,hi,mx,min(a,d),min(b,max(a,d)),max(big,d),fn);
    }
  }
};
struct Row{I A;int e,g;};
int main(int argc,char**argv){
  for(int p=2;p<=M;++p)if(!sp[p])
    for(int j=p;j<=M;j+=p){if(!sp[j])sp[j]=p;++omega[j];}
  int Ucap[]={0,atoi(argv[3]),atoi(argv[4])},wc[]={0,2174,551};
  for(T=atoi(argv[1]);T<=atoi(argv[2]);++T){
    I calls=0,legs=0,integral=0,within=0,seeds=0;
    int F=omega[T],d2=1;
    if(F==2){
      int a=1,b=T;while(b%sp[T]==0){b/=sp[T];a*=sp[T];}
      d2=max(a,b);
    }
    for(int k=1;k<=2;++k){
      if(F<1||F>2||(k==2&&T%2==0))continue;
      I t=T,c=1;while(c*c<t)++c;
      I b=d2;
      array<I,6> low=F==2?array<I,6>{1,t,t*b,t*b*b,t*b*b*b,t*t*b*b}:
                              array<I,6>{1,t,t*c,t*c*c,t*c*c*c,t*t*t};
      I hi=min<I>({138*t/k,wc[k],Ucap[k]/T,cap[k]/(1155*t*t*t)});
      for(int s=0;s<6;++s)hi=min(hi,top[k][s]/low[s]);
      for(W=max(31,T);W<=hi;++W){
        if(omega[W]!=1||gcd(W,T)!=1||(k==2&&W%2==0))continue;
        other=min(W,Ucap[k]/W);
        for(int j=1;j<=138*T/(k*W);++j){
          ++calls;
          int J=k*j*W;
          vector<Row> ar;
          for(int g=1;g<=69;++g){
            int d=abs(T*g-J);if(!d)continue;
            Factors ff;ff.add(d);ff.add(T*g+J);
            auto add=[&](I A,int e,int u,int v,int big){
              if(F==2){if(e!=3||u<d2||big<T)return;}
              else if(e==3){if(u<T)return;}
              else if(e!=4||I(u)*v<T)return;
              ar.push_back({A,e,g});
            };
            ff.visit(0,1,0,3,5-F,cap[k]/(1155LL*W*T),M,M,0,add);
          }
          if(ar.empty())continue;
          legs+=ar.size();
          sort(ar.begin(),ar.end(),[](auto x,auto y){return x.A<y.A;});
          int emin=5,emax=0;
          for(auto r:ar){emin=min(emin,r.e);emax=max(emax,r.e);}
          for(int n=1;n<=min(j,69/k);++n)if(j%n==0&&gcd(n,T)==1){
            int m=j/n;
            for(int l=1;l<=69/(k*n);++l){
              if(gcd(l,W)!=1)continue;
              int d=abs(T*l-m*W);if(!d)continue;
              Factors ff;ff.add(d);ff.add(T*l+m*W);ff.add(m,2);
              auto check=[&](I C,int ec,int,int,int){
                if(gcd<I>(C,l)!=1)return;
                B threshold=B(n)*W*C/(l*T);
                if(threshold>=ar.back().A)return;
                auto it=upper_bound(ar.begin(),ar.end(),I(threshold),
                                     [](I k,const Row&r){return k<r.A;});
                for(;it!=ar.end();++it){
                  I A=it->A; B P=B(W)*T*C*A;if(P>cap[k])break;
                  int nf=1+F+ec+it->e;
                  if(nf!=10&&nf!=11)continue;
                  if((nf==10&&!(P&1))||(nf==11&&k!=1))continue;
                  if(gcd<I>(A,n)!=1||gcd(A,C)!=1)continue;
                  int bb=(nf==10||!(P&1))?2:1;
                  B q=P*bb*bb/k,D=B(bb)*n*W*C,z=B(bb)*m*W*A;
                  B S=B(bb)*l*A*T,Vnum=B(bb)*it->g*C*T;
                  if(Vnum%(k*m))continue;
                  B V=Vnum/(k*m);
                  if(((S^D)|(V^z))&1)continue;
                  B x=(S-D)/2,y=(S+D)/2,u=(V>=z?V-z:z-V)/2,v=(V+z)/2;
                  if(!u)continue;
                  ++integral;
                  B mn=min(x,u),mx=max(y,v);
                  if(mx-mn>69*q/(mx+mn))continue;
                  ++within;
                  if((x-u)*(x+u)%q||gcd(U(x%q),U(q))!=1)continue;
                  ++seeds;
                  printf("S %d %llu %llu %llu %llu %llu\n",T,U(q),U(x),U(y),U(u),U(v));
                }
              };
              ff.visit(0,1,0,max(4,9-F-emax),10-F-emin,cap[k]/(I(W)*T*ar.front().A),
                       M,M,0,check);
            }
          }
        }
      }
    }
    printf("T %d %lld %lld %lld %lld %lld\n",T,calls,legs,integral,within,seeds);
    fflush(stdout);
  }
}
'''
first = 33
with TemporaryDirectory(prefix="squares70-") as tmp:
    p = Path(tmp)
    (p/"s.cpp").write_text(src)
    run([which("g++") or which("clang++"), "-std=c++17", "-O3",
         str(p/"s.cpp"), "-o", str(p/"s")], check=True)
    try:
        out = run([str(p/"s"), str(first), str(last), *map(str,Ucap)],
                  stdout=PIPE, check=True, timeout=258).stdout
    except TimeoutExpired as exc:
        out = exc.stdout or b""

lines = out.decode().splitlines()
done = [list(map(int,s.split()[1:])) for s in lines if s.startswith("T ")]
end = done[-1][0] if done else first-1
assert [r[0] for r in done] == list(range(first,end+1))
print("completed t:",first,"through",end,"of",last)
print("j blocks, A legs, integral before primitivity, within span, joint primitive:",
      tuple(sum(r[i] for r in done) for i in range(1,6)))
windows = wins = nseeds = 0
best = None
for line in lines:
    if not line.startswith("S "): continue
    t,q,*rr = map(int,line.split()[1:])
    if t>end: continue
    nseeds += 1
    sq = sorted(x*x for x in rr)
    assert all((s-sq[0])%q==0 for s in sq) and sq[-1]-sq[0]<=69*q
    for j in range(70-(sq[-1]-sq[0])//q):
        a = sq[0]-j*q
        ix = tuple(i for i in range(70) if (s:=a+i*q)>=0 and isqrt(s)**2==s)
        windows += 1
        if best is None or len(ix)>best[0]: best=(len(ix),a,q,ix)
        if len(ix)>=14: wins+=1; print("WIN",a,q,ix)
assert nseeds == sum(r[5] for r in done)
print("windows with multiplicity, wins, best:",windows,wins,best)
```
