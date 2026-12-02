```python
import time, tempfile, subprocess, zlib, base64
from pathlib import Path
from functools import lru_cache
from math import gcd, prod
import numpy as np
import sympy as sp

cpp = r'''
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <random>
#include <vector>
#include <gmp.h>
using namespace std;
using P=vector<unsigned>;
int deg(const P&a){return int(a.size())-1;}
void trim(P&a){while(a.size()&&!a.back())a.pop_back();}
unsigned inv(unsigned a){assert(a%Q);unsigned t=1;for(int e=Q-2;e;e/=2,a=a*a%Q)if(e&1)t=t*a%Q;return t;}
P mon(P a){if(a.size()){unsigned t=inv(a.back());for(auto&c:a)c=c*t%Q;}return a;}
P mul(const P&a,const P&b){
 if(a.empty()||b.empty())return {};
 P c(a.size()+b.size()-1);
 if(min(a.size(),b.size())<24){
  for(size_t i=0;i<a.size();i++)if(a[i])for(size_t j=0;j<b.size();j++)c[i+j]+=a[i]*b[j];
 }else{
  assert(uint64_t(min(a.size(),b.size()))*(Q-1)*(Q-1)<UINT32_MAX);
  mpz_t u,v;mpz_inits(u,v,nullptr);mpz_import(u,a.size(),-1,4,0,0,a.data());
  if(&a==&b)mpz_mul(u,u,u);
  else{mpz_import(v,b.size(),-1,4,0,0,b.data());mpz_mul(u,u,v);}
  size_t k;mpz_export(c.data(),&k,-1,4,0,0,u);assert(k<=c.size());mpz_clears(u,v,nullptr);
 }
 for(auto&v:c)v%=Q;trim(c);return c;
}
P rem(P a,const P&b,P*quot=nullptr){
 int n=deg(a),m=deg(b);assert(m>=0);
 if(quot)quot->assign(max(0,n-m+1),0);
 if(n<m)return a;
 unsigned iv=inv(b.back());
 for(int j=n-m;j>=0;j--){
  unsigned c=a[j+m]%Q*iv%Q;if(quot)(*quot)[j]=c;
  if(c)for(int i=0;i<m;i++)a[i+j]+=(Q-c)*b[i];
 }
 a.resize(m);for(auto&v:a)v%=Q;trim(a);return a;
}
P gd(P a,P b){
 while(b.size()){P c=rem(move(a),b);a=move(b);b=move(c);}return mon(move(a));
}
P divp(const P&a,const P&b){P v;assert(rem(a,b,&v).empty());return v;}
P sub(P a,const P&b){
 a.resize(max(a.size(),b.size()));for(size_t i=0;i<b.size();i++)a[i]=(a[i]+Q-b[i])%Q;trim(a);return a;
}
struct Mod{
 P f,iv;int n;
 Mod(P ff):f(move(ff)),iv{1},n(deg(f)){
  assert(n>0&&f.back()==1);P u(f.rbegin(),f.rend());
  for(int k=1;k<n;k*=2){
   int l=min(2*k,n);P v(u.begin(),u.begin()+l),t=mul(v,iv);t.resize(l);
   for(auto&i:t)i=(Q-i)%Q;t[0]=(t[0]+2)%Q;iv=mul(iv,t);iv.resize(l);
  }
 }
 P red(P a)const{
  int k=int(a.size())-n;if(k<=0)return a;
  if(k<24||n<32)return rem(move(a),f);
  if(k>n){
   P hi(a.begin()+n,a.end());hi=red(move(hi));a.resize(n+hi.size());
   copy(hi.begin(),hi.end(),a.begin()+n);trim(a);return red(move(a));
  }
  P rev(a.rbegin(),a.rbegin()+k);
  P b=k>n/2?mul(rev,iv):mul(rev,P(iv.begin(),iv.begin()+k));
  b.resize(k);reverse(b.begin(),b.end());b=mul(b,f);assert(b.size()==a.size());
  a.resize(n);for(int i=0;i<n;i++)a[i]=(a[i]+Q-b[i])%Q;trim(a);return a;
 }
 P mult(const P&a,const P&b)const{return red(mul(a,b));}
 P power(const P&a,int e)const{
  if(!e)return {1};P r=a;int i=31-__builtin_clz(unsigned(e));
  while(i--){r=mult(r,r);if(e>>i&1)r=mult(r,a);}return r;
 }
};
struct Comp{
 const Mod&M;vector<P> basis;int k;
 Comp(const Mod&m,const P&alpha):M(m),basis{{1},alpha},k(max(3,int(sqrt(m.n)*1.5))){
  for(int i=2;i<=k;i++)basis.push_back(M.mult(basis.back(),alpha));
 }
 P apply(const P&a){
  P v;
  for(int block=deg(a)/k;block>=0;block--){
   v=M.mult(v,basis[k]);v.resize(M.n);
   for(int j=0;j<k && block*k+j<=deg(a);j++){
    unsigned c=a[block*k+j];if(!c)continue;const auto&b=basis[j];
    for(size_t i=0;i<b.size();i++)v[i]+=c*b[i];
   }
   for(auto&c:v)c%=Q;trim(v);
  }
  return v;
 }
};
vector<P> out;mt19937 rng(185127);
void edf(P f,int d){
 if(deg(f)==d){out.push_back(move(f));return;}
 Mod M(f);for(;;){
  P a(M.n);for(auto&v:a)v=rng()%Q;trim(a);P b=M.power(a,(Q-1)/2),h=b;
  for(int i=1;i<d;i++)h=M.mult(M.power(h,Q),b);
  P g=gd(f,sub(h,{1}));
  if(deg(g)>0&&deg(g)<deg(f)){edf(divp(f,g),d);edf(move(g),d);return;}
 }
}
void split(const vector<P>&tree,P g,int node,int lo,int hi){
 if(deg(g)<=0)return;
 if(deg(g)<2*lo){assert(deg(g)<=hi);out.push_back(move(g));return;}
 if(lo==hi){assert(deg(g)%lo==0);edf(move(g),lo);return;}
 int mid=(lo+hi)/2;P a=gd(g,tree[node*2]),b=divp(g,a);
 split(tree,move(a),node*2,lo,mid);split(tree,move(b),node*2+1,mid+1,hi);
}
void group(vector<P>&tree,int node,int lo,int hi,const Mod&M,const P&giant,const vector<P>&baby,int end){
 if(lo==hi){tree[node]=sub(giant,baby[end-lo]);return;}
 int mid=(lo+hi)/2;
 group(tree,node*2,lo,mid,M,giant,baby,end);group(tree,node*2+1,mid+1,hi,M,giant,baby,end);
 tree[node]=M.mult(tree[node*2],tree[node*2+1]);
}
void factor(P f){
 int s=max(8,int(1.7*sqrt(deg(f))));vector<P> baby{{0,1}};P giant;int lo=1;
 while(2*lo<=deg(f)){
  Mod M(f);
  if(baby.size()==1){for(int i=1;i<=s;i++)baby.push_back(M.power(baby.back(),Q));giant=baby.back();}
  else{for(auto&a:baby)a=M.red(move(a));giant=M.red(move(giant));}
  Comp comp(M,baby[s]);
  while(2*lo<=deg(f)){
   int end=lo+s-1,hi=min(end,deg(f)/2);vector<P> tree(4*(hi-lo+1)+4);
   group(tree,1,lo,hi,M,giant,baby,end);
   P g=gd(f,tree[1]);if(deg(g)>0){f=divp(f,g);split(tree,move(g),1,lo,hi);}
   lo=end+1;if(2*lo>deg(f))break;
   giant=comp.apply(giant);
   if(3*deg(f)<2*M.n)break;
  }
 }
 if(deg(f)>0)out.push_back(move(f));
}
int main(){
 int n;assert(scanf("%d",&n)==1);P f(n+1);for(auto&v:f)assert(scanf("%u",&v)==1);
 f=mon(f);P der(n);for(int i=1;i<=n;i++)der[i-1]=i%Q*f[i]%Q;trim(der);
 if(deg(gd(f,der))>0){puts("R");return 0;}
 factor(f);P check={1};
 for(auto&a:out){check=mul(check,a);for(auto v:a)printf("%u ",v);puts("");}
 assert(check==f);
}
'''
py = r'''
import time, tempfile, subprocess
from pathlib import Path
from functools import lru_cache
from math import gcd, prod
import numpy as np
import sympy as sp
work=tempfile.TemporaryDirectory()
W=Path(work.name)
(W/"f.cc").write_text(cpp)
@lru_cache(None)
def binary(l):
    dest=W/str(l)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",f"-DQ={l}",str(W/"f.cc"),"-lgmp","-o",str(dest)],check=True)
    return dest
@lru_cache(None)
def phi(n):
    if n==1:return [-1,1]
    N=int(sp.totient(n));a=[1]+[0]*N
    for d in map(int,sp.divisors(n)):
        mu=sp.mobius(n//d)
        if mu==1:
            for j in range(N,d-1,-1):a[j]-=a[j-d]
        elif mu==-1:
            for j in range(d,N+1):a[j]+=a[j-d]
    return a
def divide(f,g):
    r=f[:];q=[0]*max(0,len(f)-len(g)+1)
    terms=[(i,c) for i,c in enumerate(g) if c]
    for j in reversed(range(len(q))):
        q[j]=a=r[j+len(g)-1]
        if a:
            for i,c in terms:r[i+j]-=a*c
    return None if any(r) else q
def strip(p):
    S=[a+b for a,b in zip(phi(35*p),phi(39*p),strict=True)]
    N=len(S)-1;center=24*(p+1);lim=7*N
    assert 2*N*N<prod((2,3,5,7,11,13,17,19,23,29))
    A,B=phi(35),phi(39)
    aa,bb,ab=(np.convolve(u,v) for u,v in ((A,A),(B,B),(A,B)))
    h=np.zeros(center+1,dtype=np.int64)
    for u,v,scale in ((aa,bb,1),(bb,aa,1),(ab,ab,2)):
        for i,a in enumerate(u):
            if a:np.add.at(h,abs(p*i+np.arange(len(v))-center),scale*a*v)
    tr=np.zeros(lim+1,dtype=np.int64);tr[1:]=h[0]
    for k in range(1,len(h)):tr[k]+=h[k::k].sum()
    tr*=np.arange(lim+1)
    for r in sp.primerange(2,lim+1):tr[r::r]-=tr[1:lim//r+1].copy()
    assert min(tr)>=0
    removed=[]
    for d in map(int,np.flatnonzero(tr[1:]==0)+1):
        g=phi(d)
        while (q:=divide(S,g)) is not None:S=q;removed.append(d)
    assert S==S[::-1] and gcd(*S)==1
    return S,removed
def trace(a,l):
    h=(len(a)-1)//2
    prev=np.array([2],dtype=np.int32);cur=np.array([0,1],dtype=np.int32)
    ans=np.zeros(h+1,dtype=np.int32);ans[0]=a[h]%l
    for k in range(1,h+1):
        if a[h+k]%l:ans[:k+1]=(ans[:k+1]+(a[h+k]%l)*cur)%l
        if k<h:
            nex=np.zeros(k+2,dtype=np.int32);nex[1:]=cur;nex[:k]=(nex[:k]-prev)%l
            prev,cur=cur,nex
    return ans.tolist()
def rem(a,b,l):
    a=a[:];iv=pow(b[-1],-1,l)
    for j in range(len(a)-len(b),-1,-1):
        c=a[j+len(b)-1]*iv%l
        if c:
            for i,v in enumerate(b):a[i+j]=(a[i+j]-c*v)%l
    a=a[:len(b)-1]
    while a and not a[-1]:a.pop()
    return a
def res(a,b,l):
    v=1
    while len(b)>1:
        m,n=len(a)-1,len(b)-1;r=rem(a,b,l)
        if not r:return 0
        v=v*(-1 if m*n%2 else 1)*pow(b[-1],m+1-len(r),l)%l
        a,b=b,r
    return v*pow(b[0],len(a)-1,l)%l if b else 0
def ev(g,t,l):
    v=0
    for c in reversed(g):v=(t*v+c)%l
    return v
def orders(p):
    ds=[]
    for d in map(int,sp.divisors(p-1)):
        m=d//2 if not d%2 else d
        if d not in (35,39) and m>1 and m%2 and sp.n_order(2,m)==sp.totient(m):ds.append(d)
    return ds
def test(R,p,l,ds,timeout):
    H=trace(R,l);n=len(H)-1
    z=subprocess.run([str(binary(l))],input=str(n)+"\n"+" ".join(map(str,H)),capture_output=True,text=True,timeout=timeout)
    if z.returncode:raise RuntimeError(z.stderr)
    if z.stdout.startswith("R"):return None
    fs=sorted((list(map(int,s.split())) for s in z.stdout.splitlines()),key=lambda g:(len(g),g))
    a=sum(R);b=sum(R[::2])-sum(R[1::2])
    assert a in (1,2) and b in (1,2) and sum(len(g)-1 for g in fs)==n
    hs=[trace(phi(d),l) for d in ds]
    rows=[(len(g)-1,ev(g,2,l),(-1)**(len(g)-1)*ev(g,-2,l)%l,
           *(pow(res(h,rem(g,h,l),l),2,l) for h in hs)) for g in fs]
    flag=2 in (a,b) or any(pow((-1)**k*u*v%l,(l-1)//2,l)==l-1 for k,u,v,*_ in rows)
    if len(rows)>20:return None
    allowed=[{1,a},{1,b}]+[{1,pow(2,len(phi(d))-1,l)} for d in ds]
    counts=[0]*(1+len(allowed));surv=set()
    def visit(i,k,r):
        if i<len(rows):
            visit(i+1,k,r)
            g=rows[i];visit(i+1,k+g[0],tuple(a*b%l for a,b in zip(r,g[1:])))
        elif 0<k<n:
            counts[0]+=1
            for j,(a,b) in enumerate(zip(r,allowed)):
                if a not in b:break
                counts[j+1]+=1
            else:surv.add(k)
    visit(0,0,(1,)*len(allowed))
    return surv,flag,counts
def scan(ps,budget):
    start=time.monotonic();done=[];pending=[]
    for p in ps:
        if time.monotonic()-start>budget-5:break
        R,removed=strip(p);ds=orders(p);common=None;flag=False
        for l in (17,47,5,7,101):
            left=budget-(time.monotonic()-start)
            if left<4:break
            try:t=test(R,p,l,ds,min(left-2,100))
            except subprocess.TimeoutExpired:
                print("timeout",p,l,flush=True);continue
            if t is None:continue
            D,b,counts=t;common=D if common is None else common&D;flag|=b
            print("sieve",p,l,"removed",removed,"counts",counts,"common",len(common),flush=True)
            if not common and flag:
                done.append(p);break
        if p not in done:pending.append(p)
    print("certified",done,"pending among attempted",pending,"time",round(time.monotonic()-start,1),flush=True)
'''
exec(py)
print("Reusable standalone backend (zlib/base85):",base64.b85encode(zlib.compress(("cpp="+repr(cpp)+"\n"+py).encode(),9)).decode(),flush=True)
# Cross-check the accelerated DDF against the previous priority certificate, then extend the scan.
R,removed=strip(251)
check=test(R,251,17,orders(251),35)
assert not removed and check==(set(),True,[510,85,10,1,0,0,0,0,0])
print("priority certificate reproduced",flush=True)
scan(sp.primerange(257,998),260)
work.cleanup()
```
