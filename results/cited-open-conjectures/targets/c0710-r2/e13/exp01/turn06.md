```python
from pathlib import Path
from tempfile import mkdtemp
from subprocess import run, PIPE, TimeoutExpired
from shutil import which
from math import isqrt, gcd

# Index A-legs by their mandatory sign at w, instead of testing their
# Cartesian product with the C-legs. Write g/(kappa*m)=G/M in lowest
# terms. The two complementary legs divided by b are l*A*t and G*C*t/M.
# The latter is integral; M | C*t. Both are units at w. The root signs
# at w therefore force M*A/G = +/- C/l (mod w). For w a power of 2
# the primitive roots agree up to sign modulo 2*w, so modulo w suffices.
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
const int wc[]={0,2174,551},uc[]={0,390729,50283};
const I top[3][6]={{},{125681,8219628,384837156,14011088105LL,414462423151LL,10159633649440LL},
 {21869,793988,21637962,475072355,8726390047LL,136386877495LL}};
const int L=140000;
int sp[L+1],om[L+1],W,T,other,F,K,epoch;
struct Packed{int p[7],e[7],s=0;} pf[L+1];
struct Factors{
  int p[24],e[24],s=0;
  void add(int v,int mul=1,int exclude=1){
    assert(v>0&&v<=L);
    const auto &f=pf[v];
    for(int h=0;h<f.s;++h){
      int d=f.p[h];
      if(d>other||T%d==0||W%d==0||exclude%d==0||(K==2&&d==2))continue;
      int i=0;while(i<s&&p[i]!=d)++i;
      if(i==s){p[s]=d;e[s++]=0;} e[i]+=f.e[h]*mul;
    }
  }
  template<class Fn> void visit(int i,I val,int cnt,int lo,int hi,I mx,
                                 int a,int b,int big,Fn& fn){
    if(cnt+s-i<lo)return;
    if(i==s||cnt==hi){if(cnt>=lo)fn(val,cnt,a,b,big);return;}
    visit(i+1,val,cnt,lo,hi,mx,a,b,big,fn);
    I pw=1;
    for(int h=1;h<=e[i];++h){
      pw*=p[i];if(pw>other||val>mx/pw)break;
      int d=pw;
      visit(i+1,val*pw,cnt+1,lo,hi,mx,min(a,d),min(b,max(a,d)),max(big,d),fn);
    }
  }
};
struct Arow{I A;int e,g;};
struct Link{I A;int e,G,M,next;};
struct Crow{I C;int e;};
vector<Crow> cache[139][70];
int stamp[139][70];
int inverse(int a,int w){
  int b=w,x=1,y=0;
  while(b){int q=a/b;a-=q*b;swap(a,b);x-=q*y;swap(x,y);}
  return a==1?(x%w+w)%w:0;
}
int main(int argc,char**argv){
  for(int p=2;p<=L;++p)if(!sp[p])
    for(int i=p;i<=L;i+=p){if(!sp[i])sp[i]=p;++om[i];}
  for(int i=2;i<=L;++i){
    int x=i;
    while(x>1){
      int p=sp[x],e=0;do{x/=p;++e;}while(x%p==0);
      auto &f=pf[i];f.p[f.s]=p;f.e[f.s++]=e;
    }
  }
  for(T=atoi(argv[1]);T<=atoi(argv[2]);++T){
    I blocks=0,legs=0,lookups=0,matched=0,within=0,seeds=0;
    F=om[T];int d2=1;
    if(F==2){int a=1,b=T;while(b%sp[T]==0){b/=sp[T];a*=sp[T];}d2=max(a,b);}
    for(K=1;K<=2;++K){
      if(F>2||!F||(K==2&&T%2==0))continue;
      I t=T,c=1,b=d2;while(c*c<t)++c;
      array<I,6> low=F==2?array<I,6>{1,t,t*b,t*b*b,t*b*b*b,t*t*b*b}:
                              array<I,6>{1,t,t*c,t*c*c,t*c*c*c,t*t*t};
      I hi=min<I>({138*t/K,wc[K],uc[K]/T,cap[K]/(1155*t*t*t)});
      for(int s=0;s<6;++s)hi=min(hi,top[K][s]/low[s]);
      for(W=max(31,T);W<=hi;++W){
        if(om[W]!=1||gcd(W,T)!=1||(K==2&&W%2==0))continue;
        ++epoch;other=min(W,uc[K]/W);
        int inv[139];for(int i=1;i<=138;++i)inv[i]=inverse(i,W);
        for(int j=1;j<=138*T/(K*W);++j){
          ++blocks;int J=K*j*W;
          vector<Arow> ar;
          for(int g=1;g<=69;++g){
            int d=abs(T*g-J);if(!d)continue;
            Factors ff;ff.add(d);ff.add(T*g+J);
            auto add=[&](I A,int e,int u,int v,int big){
              if(F==2){if(e!=3||u<d2||big<T)return;}
              else if(e==3){if(u<T)return;}
              else if(e!=4||I(u)*v<T)return;
              ar.push_back({A,e,g});
            };
            ff.visit(0,1,0,3,5-F,cap[K]/(1155LL*W*T),L,L,0,add);
          }
          if(ar.empty())continue;
          legs+=ar.size();
          for(int n=1;n<=min(69/K,j);++n)if(j%n==0&&gcd(n,T)==1){
            int m=j/n;
            vector<int> head(W/2+1,-1);
            vector<Link> rows; rows.reserve(ar.size());
            for(auto r:ar){
              int d=gcd(K*m,r.g),G=r.g/d,M=K*m/d;
              if(!inv[G]||!inv[M]||gcd<I>(r.A,n)!=1)continue;
              int key=(r.A%W)*M%W*inv[G]%W;key=min(key,W-key);
              int h=head[key];head[key]=rows.size();rows.push_back({r.A,r.e,G,M,h});
            }
            if(rows.empty())continue;
            for(int l=1;l<=69/(K*n);++l){
              if(!inv[l])continue;
              int d=abs(T*l-m*W);if(!d)continue;
              auto &cs=cache[m][l];
              if(stamp[m][l]!=epoch){
                stamp[m][l]=epoch;cs.clear();
                Factors ff;ff.add(d,1,l);ff.add(T*l+m*W,1,l);ff.add(m,2,l);
                auto addc=[&](I C,int e,int,int,int){cs.push_back({C,e});};
                ff.visit(0,1,0,4,7-F,cap[K]/(I(W)*T),L,L,0,addc);
              }
              for(auto cr:cs){
                I C=cr.C;
                int key=(C%W)*inv[l]%W; key=min(key,W-key);
                ++lookups;
                for(int h=head[key];h!=-1;h=rows[h].next){
                  auto r=rows[h];I A=r.A;
                  int nf=1+F+cr.e+r.e;
                  if(nf!=10&&nf!=11)continue;
                  B P=B(W)*T*C*A;
                  if(P>cap[K]||(nf==10&&!(P&1))||(nf==11&&K!=1))continue;
                  B d0=B(n)*W*C,s0=B(l)*A*T,ct=B(C)*T;
                  if(s0<=d0||ct%r.M||gcd(A,C)!=1)continue;
                  ++matched;
                  int bb=(nf==10||!(P&1))?2:1;
                  B q=P*bb*bb/K,D=bb*d0,S=bb*s0,z=B(bb)*m*W*A,V=bb*(ct/r.M)*r.G;
                  if(((S^D)|(V^z))&1)continue;
                  B x=(S-D)/2,y=(S+D)/2,u=(V>=z?V-z:z-V)/2,v=(V+z)/2;
                  if(!u)continue;
                  B mn=min(x,u),mx=max(y,v);
                  if(mx-mn>69*q/(mx+mn))continue;
                  ++within;
                  if((x-u)*(x+u)%q||gcd(U(x%q),U(q))!=1)continue;
                  ++seeds;
                  printf("S %d %llu %llu %llu %llu %llu\n",T,U(q),U(x),U(y),U(u),U(v));
                }
              }
            }
          }
        }
      }
    }
    printf("T %d %lld %lld %lld %lld %lld %lld\n",T,blocks,legs,lookups,matched,within,seeds);
    fflush(stdout);
  }
}
'''
work=Path(mkdtemp(prefix="squares70-indexed-"))
print("runner:",work,flush=True)
(work/"s.cpp").write_text(src)
exe=str(work/"s")
run([which("g++") or which("clang++"),"-O3","-std=c++17",str(work/"s.cpp"),"-o",exe],check=True)
def evaluate(raw,first):
    lines=raw.decode().splitlines()
    done=[list(map(int,s.split()[1:])) for s in lines if s.startswith("T ") and len(s.split())==8]
    end=done[-1][0] if done else first-1
    assert [r[0] for r in done]==list(range(first,end+1))
    print("completed t:",first,end,"blocks,A legs,C lookups,matched,within,primitive:",
          tuple(sum(r[i] for r in done) for i in range(1,7)),flush=True)
    windows=seeds=wins=0
    best=None
    for s in lines:
        if not s.startswith("S "): continue
        t,q,*rr=map(int,s.split()[1:])
        if t>end:continue
        sq=sorted(x*x for x in rr)
        assert q>0 and gcd(sq[0],q)==1 and all((v-sq[0])%q==0 for v in sq)
        gap=(sq[-1]-sq[0])//q
        assert gap<=69
        seeds+=1
        for j in range(70-gap):
            a=sq[0]-j*q
            ix=tuple(i for i in range(70) if (v:=a+i*q)>=0 and isqrt(v)**2==v)
            windows+=1
            if best is None or len(ix)>best[0]:best=len(ix),a,q,ix
            if len(ix)>=14:wins+=1;print("WIN",a,q,ix)
    assert seeds==sum(r[-1] for r in done)
    print("windows with multiplicity, wins, best:",windows,wins,best,flush=True)
    return end

# End-to-end regression against the known joint seed in 33..88 is kept
# separate from the new tranche so the intervals can be audited separately.
try:
    raw=run([exe,"89","625"],stdout=PIPE,timeout=253,check=True).stdout
except TimeoutExpired as e:
    raw=e.stdout or b""
evaluate(raw,89)
```
