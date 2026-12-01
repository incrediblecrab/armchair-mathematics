```python
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction
from math import comb
import subprocess, time

# Separate the first nonvertical step. The vertical block of (F*)^{-1}
# is (F*_D)^{-1}, so H_D = sum_{J flat of D} F*_[0,J] E[k-rk J],
# where E[n] is H* for the same circuit with n empty kernel dimensions.
# At most [k choose j]_2 distinct j-spans occur. Within each j-span,
# adding the missing projective points increases every gamma coefficient
# of F* by Thm 6.6 (all summands are gamma-positive with matching centers).
cpp=r'''
#include <gmpxx.h>
#include <vector>
#include <fstream>
#include <cstdlib>
using namespace std;
using Z=mpz_class; using P=vector<Z>;
void add(P &v,const P &w,const Z &m,int s){
 for(size_t i=0;i<w.size();++i)
  if(s>0)mpz_addmul(v[i].get_mpz_t(),w[i].get_mpz_t(),m.get_mpz_t());
  else mpz_submul(v[i].get_mpz_t(),w[i].get_mpz_t(),m.get_mpz_t());
}
void print(ofstream &out,P &p){for(auto &z:p)out<<z.get_str(16)<<" ";out<<"\n";}
int main(int argc,char**argv){
 int T=atoi(argv[1]),K=atoi(argv[2]);ofstream out(argv[3]);
 vector<vector<Z>> G(K+1,vector<Z>(K+1));
 for(int n=0;n<=K;++n){G[n][0]=G[n][n]=1;for(int j=1;j<n;++j)G[n][j]=G[n-1][j-1]+(G[n-1][j]<<j);}
 vector<P> F(K+1);F[0]={1};print(out,F[0]);
 for(int n=1;n<=K;++n){
  P v(n+2),p(n+1);for(int j=0;j<n;++j)add(v,F[j],G[n][j],(n-j)%2?1:-1);
  Z run=0;for(int i=0;i<=n/2;++i){run+=v[i]-v[n+1-i];p[i]=p[n-i]=run;}
  F[n]=p;print(out,p);
 }
 vector<vector<P>> H(T+1,vector<P>(K+1));
 for(int t=0;t<=T;++t){
  vector<P> W(K+1);
  for(int n=0;n<=K;++n){
   int d=t+n;W[n].resize(d+1);
   if(!d){H[t][n]={1};continue;}
   for(int s=0;s<t;++s)if(s||n){
    Z m=1;if(s)mpz_bin_uiui(m.get_mpz_t(),t+1,t-s);
    m<<=(t-s)*n;add(W[n],H[s][n],m,(t-s)%2?1:-1);
   }
   P V=W[n];for(int h=0;h<n;++h)add(V,W[h],G[n][h],(n-h)%2?-1:1);
   P p(d);Z run=d%2?1:-1;
   for(int i=0;i<=(d-1)/2;++i){run+=V[i]-V[d-i];p[i]=p[d-1-i]=run;}
   if(t==T)print(out,p);
   else{H[t][n]=p;for(int i=0;i<d;++i)W[n][i]-=p[i];}
  }
 }
}
'''

def val(p,a,b):
    # Numerator in homogeneous degree len(p)-1; b is a power of two.
    shift=b.bit_length()-1
    v=p[-1]
    for i,c in enumerate(reversed(p[:-1]),1):
        v=(c<<(i*shift))+a*v
    return v

def sep(p):
    n=(len(p)-1)//2
    e=max(1,max((c.bit_length()-p[0].bit_length()+j+2)//j for j,c in enumerate(p) if j))+1
    for level in (4,6,8,10):
        L=1<<level
        grid=[Fraction(0)]+[Fraction(L+i,L<<(j+1)) for j in reversed(range(e)) for i in range(L)]
        changes=[]; last=0
        for i,s in enumerate(grid):
            v=val(p,-s.numerator,s.denominator); sg=(v>0)-(v<0)
            if sg and sg!=last: changes.append(i);last=sg
        if len(changes)==n+1:
            ss=[grid[0]]+[grid[(i+j-1)//2] for i,j in zip(changes[1:],changes[2:]+[len(grid)])]
            if all((-1)**i*val(p,-s.numerator,s.denominator)>0 for i,s in enumerate(ss)):return ss
    raise ArithmeticError("no witnesses")

def gamma(p):
    n=len(p)-1; out=[]
    for i in range(n//2+1):
        out.append(p[i]-sum(c*comb(n-2*j,i-j) for j,c in enumerate(out)))
    assert min(out)>=0
    return out

def bound(T,k,F,E,ss):
    g=[gamma(p) for p in F]
    ga=[1]
    for j in range(1,k+1):
        ga.append(ga[-1]*((1<<(k-j+1))-1)//((1<<j)-1))
    worst=0; bad=0; where=None
    for i,s in enumerate(ss):
        a,b=s.numerator,s.denominator; ab=a*b; c=b-a
        pabs=[abs(val(p,-a,b)) for p in E]
        base=pabs[-1]; assert base
        # Absolute bound after multiplying by b^deg(H), using gamma monotonicity.
        tot=0
        cp=[1]; abp=[1]
        for j in range(k):cp.append(cp[-1]*c)
        for j in range(k//2):abp.append(abp[-1]*ab)
        for j in range(1,k+1):
            gam=sum(z*abp[l]*cp[j-2*l] for l,z in enumerate(g[j]))
            tot += ga[j]*pabs[k-j]*gam
        bad+=int(tot>=base)
        ceilppm=(tot*1000000+base-1)//base
        if ceilppm>worst:worst=ceilppm;where=s
    return worst,bad,str(where)

with TemporaryDirectory() as td:
    path=Path(td)
    (path/"sol.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(path/"sol.cpp"),"-lgmpxx","-lgmp","-o",str(path/"sol")],check=True)
    for T,K in [(2,16),(4,16),(7,24),(11,192),(12,192),(191,12)]:
        tm=time.monotonic()
        subprocess.run([str(path/"sol"),str(T),str(K),str(path/"out")],check=True)
        with (path/"out").open() as f: rows=[[int(z,16) for z in line.split()] for line in f]
        F,E=rows[:K+1],rows[K+1:]
        assert len(E)==K+1 and F[1]==[1,1] and F[2]==[2,5,2]
        for k in sorted({min(K,4),min(K,12),K}):
            ss=sep(E[k]); res=bound(T,k,F[:k+1],E[:k+1],ss)
            print("base rank,k,degree,witness count, (upper error ppm, unsuccessful witnesses, argmax), sec",
                  T,k,T+k-1,len(ss),res,round(time.monotonic()-tm,2),flush=True)
            if (T,k)==(11,12):print("exact sample points:",*[str(s) for s in ss],flush=True)
```
