```python
import os, shutil, subprocess, tempfile, time
from pathlib import Path
from math import gcd
import sympy as sp

work = Path(tempfile.mkdtemp(prefix="nicol35_", dir=".")).resolve()
print("work:", work, flush=True)
src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
#include <gmp.h>
using namespace std;
using P=vector<int>;
int q;
mt19937 gen(782913);
void trim(P& a){while(!a.empty()&&!a.back())a.pop_back();}
int inv(int a){int r=1;for(int e=q-2;e;e/=2,a=a*a%q)if(e&1)r=r*a%q;return r;}
P mon(P a){if(a.empty())return a;int c=inv(a.back());for(int&v:a)v=v*c%q;return a;}
P mul(const P&a,const P&b){
 if(a.empty()||b.empty())return {};
 P c(a.size()+b.size()-1);
 if(min(a.size(),b.size())<23){
  for(size_t i=0;i<a.size();i++)if(a[i])for(size_t j=0;j<b.size();j++)c[i+j]+=a[i]*b[j];
  for(int&v:c)v%=q;trim(c);return c;
 }
 assert(uint64_t(min(a.size(),b.size()))*(q-1)*(q-1)<UINT32_MAX);
 mpz_t x,y;mpz_inits(x,y,nullptr);
 mpz_import(x,a.size(),-1,4,0,0,a.data());
 if(&a==&b)mpz_mul(x,x,x);
 else{mpz_import(y,b.size(),-1,4,0,0,b.data());mpz_mul(x,x,y);}
 size_t k=0;mpz_export(c.data(),&k,-1,4,0,0,x);assert(k<=c.size());
 mpz_clears(x,y,nullptr);for(int&v:c)v=uint32_t(v)%q;trim(c);return c;
}
P rem(P a,const P&b,P* quotient=nullptr){
 assert(!b.empty());int n=a.size(),m=b.size(),iv=inv(b.back());
 if(quotient)quotient->assign(max(0,n-m+1),0);
 for(int j=n-m;j>=0;j--){
  int c=(a[j+m-1]%q)*iv%q;
  if(quotient)(*quotient)[j]=c;
  if(c){int t=q-c;for(int i=0;i<m-1;i++)a[i+j]+=t*b[i];}
 }
 a.resize(min(n,m-1));for(int&v:a)v%=q;trim(a);return a;
}
P gd(P a,P b){
 while(!b.empty()){P c=rem(move(a),b);a=move(b);b=move(c);}
 return mon(move(a));
}
P quo(P a,const P&b){P v;P r=rem(move(a),b,&v);assert(r.empty());return v;}
P diff(P a,int j){if(int(a.size())<=j)a.resize(j+1);a[j]=(a[j]+q-1)%q;trim(a);return a;}
struct Mod{
 P f,iv;int n;
 Mod(P ff):f(move(ff)),n(int(f.size())-1){
  assert(n>0&&f.back()==1);P u(f.rbegin(),f.rend());iv={1};
  for(int k=1;k<n;k*=2){
   int l=min(2*k,n);P v(u.begin(),u.begin()+l);
   P t=mul(v,iv);t.resize(l);
   for(int&i:t)i=(q-i)%q;t[0]=(t[0]+2)%q;
   iv=mul(iv,t);iv.resize(l);
  }
 }
 P red(P a)const{
  int k=int(a.size())-n;if(k<=0)return a;
  if(k<20||n<40)return rem(move(a),f);
  assert(k<=n);P rev(a.rbegin(),a.rbegin()+k);
  P qi;
  if(k==n)qi=mul(rev,iv);else{P it(iv.begin(),iv.begin()+k);qi=mul(rev,it);}
  qi.resize(k);reverse(qi.begin(),qi.end());P b=mul(qi,f);
  assert(b.size()==a.size());a.resize(n);
  for(int i=0;i<n;i++)a[i]=(a[i]+q-b[i])%q;trim(a);return a;
 }
 P mult(const P&a,const P&b)const{return red(mul(a,b));}
 P power(P a,int e)const{
  P r={1};while(e){if(e&1)r=(r==P{1}?a:mult(r,a));e/=2;if(e)a=mult(a,a);}return r;
 }
};
vector<P> out;
void edf(P f,int d){
 if(int(f.size())==d+1){out.push_back(move(f));return;}
 Mod M(f);
 for(;;){
  P a(M.n);for(int&v:a)v=gen()%q;trim(a);P b=M.power(a,(q-1)/2),h=b;
  for(int i=1;i<d;i++)h=M.mult(M.power(h,q),b);
  P g=gd(f,diff(h,0));
  if(g.size()>1&&g.size()<f.size()){edf(quo(f,g),d);edf(move(g),d);return;}
 }
}
void factor(P f){
 P der(f.size()-1);for(size_t i=1;i<f.size();i++)der[i-1]=int(i%q)*f[i]%q;
 trim(der);if(gd(f,der).size()!=1){cout<<"RAMIFIED\n";return;}
 int d=1;P x={0,1},h=x;
 while(2*d<=int(f.size())-1){
  Mod M(f);
  bool changed=false;
  while(2*d<=M.n&&!changed){
   vector<P> hs;P prod={1};int first=d;
   for(int j=0;j<20&&2*d<=M.n;j++,d++){
    h=M.power(h,q);hs.push_back(diff(h,1));prod=M.mult(prod,hs.back());
   }
   P g=gd(f,prod);
   if(g.size()>1){
    f=quo(f,g);changed=true;
    for(size_t j=0;j<hs.size()&&g.size()>1;j++){
     P u=gd(g,hs[j]);if(u.size()>1){g=quo(g,u);edf(move(u),first+j);}
    }
    assert(g.size()==1);
    if(f.size()>1)h=rem(move(h),f);
   }
  }
 }
 if(f.size()>1)out.push_back(move(f));
}
int main(){
 int n;cin>>q>>n;P f(n+1);for(int&v:f){cin>>v;v=(v%q+q)%q;}
 f=mon(f);factor(f);
 if(!out.empty()){P t={1};for(auto&g:out)t=mul(t,g);assert(t==f);}
 for(auto&g:out){for(int c:g)cout<<c<<' ';cout<<'\n';}
}
'''
(work/"factor.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
cmd = [cc,"-std=c++17","-O3","-o",str(work/"factor"),str(work/"factor.cpp"),"-lgmp"]
build = subprocess.run(cmd, capture_output=True, text=True)
print("compiler:", cc, "status:", build.returncode, build.stderr[:1200], flush=True)

helper = r'''
import subprocess, time
from pathlib import Path
import sympy as sp
from math import gcd, prod
W=Path(__file__).resolve().parent
def phi(n):
    if n==1: return [-1,1]
    N=int(sp.totient(n)); a=[1]+[0]*N
    for d in map(int,sp.divisors(n)):
        mu=sp.mobius(n//d)
        if mu==1:
            for j in range(N,d-1,-1):a[j]-=a[j-d]
        elif mu==-1:
            for j in range(d,N+1):a[j]+=a[j-d]
    return a
def S(p):
    return [a+b for a,b in zip(phi(35*p),phi(39*p),strict=True)]
def factors(R,l,timeout):
    s=f"{l} {len(R)-1}\n"+" ".join(map(str,R))+"\n"
    z=subprocess.run([str(W/"factor")],input=s,capture_output=True,text=True,timeout=timeout)
    if z.returncode: raise RuntimeError(z.stderr)
    if z.stdout.startswith("RAMIFIED"):return None
    fs=[list(map(int,a.split())) for a in z.stdout.splitlines()]
    assert sum(len(f)-1 for f in fs)==len(R)-1
    return sorted(fs,key=lambda f:(len(f),f))
def modrem(a,b,l):
    a=a[:]; iv=pow(b[-1],-1,l)
    for k in range(len(a)-len(b),-1,-1):
        c=a[k+len(b)-1]*iv%l
        if c:
            for j,v in enumerate(b):a[k+j]=(a[k+j]-c*v)%l
    a=a[:len(b)-1]
    while a and not a[-1]:a.pop()
    return a
def resultant(a,b,l):
    v=1
    while len(b)>1:
        m,n=len(a)-1,len(b)-1;r=modrem(a,b,l)
        if not r:return 0
        v=v*(-1 if m*n%2 else 1)*pow(b[-1],m-(len(r)-1),l)%l
        a,b=b,r
    return v*pow(b[0],len(a)-1,l)%l if b else 0
def norm(f,d,l):
    a=[0]*d
    for i,c in enumerate(f):a[i%d]+=c
    h=phi(d);r=modrem([c%l for c in a],h,l)
    return resultant(h,r,l) if r else 0
def sieve(R,p,l,ds,timeout=140):
    t=time.monotonic();fs=factors(R,l,timeout)
    if fs is None:
        print("ramified",p,l,flush=True);return False
    rows=[(len(f)-1,f[0],sum(f)%l,(sum(f[::2])-sum(f[1::2]))%l,
           *(norm(f,d,l) for d in ds)) for f in fs]
    print("p,ell,seconds",p,l,round(time.monotonic()-t,2),"d =",ds,"rows =",rows,flush=True)
    ok=[{1,2}]*3+[{1,pow(2,int(sp.totient(d)),l)} for d in ds]
    counts=[0]*(len(ok)+1);surv=set()
    def visit(i,k,r):
        if i<len(rows):
            visit(i+1,k,r)
            f=rows[i];visit(i+1,k+f[0],tuple(a*b%l for a,b in zip(r,f[1:])))
        elif 0<k<len(R)-1 and not k%2:
            counts[0]+=1
            for j,(a,b) in enumerate(zip(r,ok)):
                if a not in b:break
                counts[j+1]+=1
            else:surv.add(k)
    if len(fs)>23:
        print("too many subsets",len(fs),flush=True);return False
    visit(0,0,(1,)*len(ok))
    print("counts",counts,"surviving degrees",sorted(surv),flush=True)
    return not surv
'''
(work/"helpers.py").write_text(helper)
if not build.returncode:
    import sys
    sys.path.insert(0,str(work))
    from helpers import S, sieve
    for p, ds in ((23,[11,22]),(251,[5,10,25,50,125,250])):
        R=S(p)
        for ell in (17,47):
            try:
                if sieve(R,p,ell,ds,timeout=100 if p==251 else 12):break
            except subprocess.TimeoutExpired:
                print("timed out:",p,ell,flush=True)
                break
```
