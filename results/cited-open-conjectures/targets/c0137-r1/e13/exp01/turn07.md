```python
import subprocess, tempfile, time
from pathlib import Path
from functools import lru_cache
from math import gcd, prod
import numpy as np
import sympy as sp

start = time.monotonic()
cpp = r'''
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <vector>
#include <random>
#include <gmp.h>
using namespace std;
using P=vector<unsigned>;
int deg(const P&a){return int(a.size())-1;}
void trim(P&a){while(a.size()&&!a.back())a.pop_back();}
unsigned inv(unsigned a){unsigned r=1;assert(a);for(int e=Q-2;e;e/=2,a=a*a%Q)if(e&1)r=r*a%Q;return r;}
P mon(P a){if(a.size()){unsigned c=inv(a.back());for(auto&v:a)v=v*c%Q;}return a;}
P mul(const P&a,const P&b){
 if(a.empty()||b.empty())return {};
 P c(a.size()+b.size()-1);
 if(min(a.size(),b.size())<24){
  for(size_t i=0;i<a.size();i++)if(a[i])for(size_t j=0;j<b.size();j++)c[i+j]+=a[i]*b[j];
 }else{
  assert(uint64_t(min(a.size(),b.size()))*(Q-1)*(Q-1)<UINT32_MAX);
  mpz_t x,y;mpz_inits(x,y,nullptr);mpz_import(x,a.size(),-1,4,0,0,a.data());
  if(&a==&b)mpz_mul(x,x,x);
  else{mpz_import(y,b.size(),-1,4,0,0,b.data());mpz_mul(x,x,y);}
  size_t k;mpz_export(c.data(),&k,-1,4,0,0,x);assert(k<=c.size());mpz_clears(x,y,nullptr);
 }
 for(auto&v:c)v%=Q;trim(c);return c;
}
P rem(P a,const P&b,P*quot=nullptr){
 int n=deg(a),m=deg(b);assert(m>=0);
 if(quot)quot->assign(max(0,n-m+1),0);if(n<m)return a;
 unsigned iv=inv(b.back());
 for(int j=n-m;j>=0;j--){
  unsigned c=a[j+m]%Q*iv%Q;if(quot)(*quot)[j]=c;
  if(c)for(int i=0;i<m;i++)a[i+j]+=(Q-c)*b[i];
 }
 a.resize(m);for(auto&v:a)v%=Q;trim(a);return a;
}
P gd(P a,P b){while(b.size()){P c=rem(move(a),b);a=move(b);b=move(c);}return mon(move(a));}
P quo(const P&a,const P&b){P v;assert(rem(a,b,&v).empty());return v;}
P sub(P a,const P&b){
 a.resize(max(a.size(),b.size()));for(size_t i=0;i<b.size();i++)a[i]=(a[i]+Q-b[i])%Q;trim(a);return a;
}
struct Mod{
 P f,iv;int n;
 Mod(P ff):f(move(ff)),iv{1},n(deg(f)){
  P u(f.rbegin(),f.rend());for(int k=1;k<n;k*=2){
   int l=min(2*k,n);P v(u.begin(),u.begin()+l),t=mul(v,iv);t.resize(l);
   for(auto&i:t)i=(Q-i)%Q;t[0]=(t[0]+2)%Q;iv=mul(iv,t);iv.resize(l);
  }
 }
 P red(P a)const{
  int k=int(a.size())-n;if(k<=0)return a;if(k<24||n<32)return rem(move(a),f);
  if(k>n){P h(a.begin()+n,a.end());h=red(move(h));a.resize(n+h.size());copy(h.begin(),h.end(),a.begin()+n);trim(a);return red(move(a));}
  P rev(a.rbegin(),a.rbegin()+k),b=k>n/2?mul(rev,iv):mul(rev,P(iv.begin(),iv.begin()+k));
  b.resize(k);reverse(b.begin(),b.end());b=mul(b,f);assert(b.size()==a.size());
  a.resize(n);for(int i=0;i<n;i++)a[i]=(a[i]+Q-b[i])%Q;trim(a);return a;
 }
 P mult(const P&a,const P&b)const{return red(mul(a,b));}
 P power(const P&a,int e)const{
  if(!e)return {1};P r=a;int i=31-__builtin_clz(unsigned(e));while(i--){r=mult(r,r);if(e>>i&1)r=mult(r,a);}return r;
 }
};
struct Comp{
 const Mod&m;vector<P>b;int k;
 Comp(const Mod&M,const P&a):m(M),b{{1},a},k(max(3,int(1.5*sqrt(M.n)))){
  for(int j=2;j<=k;j++)b.push_back(m.mult(b.back(),a));
 }
 P apply(const P&a)const{
  P v;for(int t=deg(a)/k;t>=0;t--){
   v=m.mult(v,b[k]);v.resize(m.n);
   for(int j=0;j<k&&t*k+j<=deg(a);j++)if(unsigned c=a[t*k+j])
    for(size_t i=0;i<b[j].size();i++)v[i]+=c*b[j][i];
   for(auto&c:v)c%=Q;trim(v);
  }return v;
 }
};
vector<P>out;mt19937 rng(185127);
void edf(P f,int d){
 if(deg(f)==d){out.push_back(move(f));return;}
 Mod m(f);for(;;){
  P a(m.n);for(auto&v:a)v=rng()%Q;trim(a);P b=m.power(a,(Q-1)/2),h=b;
  for(int i=1;i<d;i++)h=m.mult(m.power(h,Q),b);
  P g=gd(f,sub(h,{1}));if(deg(g)>0&&deg(g)<deg(f)){edf(quo(f,g),d);edf(move(g),d);return;}
 }
}
void tree(vector<P>&v,int i,int lo,int hi,const Mod&m,const P&h,const vector<P>&b,int end){
 if(lo==hi){v[i]=sub(h,b[end-lo]);return;}
 int mid=(lo+hi)/2;tree(v,2*i,lo,mid,m,h,b,end);tree(v,2*i+1,mid+1,hi,m,h,b,end);v[i]=m.mult(v[2*i],v[2*i+1]);
}
void split(const vector<P>&v,P g,int i,int lo,int hi){
 if(deg(g)<=0)return;
 if(deg(g)<2*lo){assert(lo<=deg(g)&&deg(g)<=hi);out.push_back(move(g));return;}
 if(lo==hi){assert(deg(g)%lo==0);edf(move(g),lo);return;}
 int mid=(lo+hi)/2;P a=gd(g,v[2*i]),b=quo(g,a);split(v,move(a),2*i,lo,mid);split(v,move(b),2*i+1,mid+1,hi);
}
void factor(P f){
 int s=max(8,int(1.7*sqrt(deg(f)))),lo=1;vector<P>b{{0,1}};P h;
 while(2*lo<=deg(f)){
  Mod m(f);
  if(b.size()==1){for(int i=1;i<=s;i++)b.push_back(m.power(b.back(),Q));h=b.back();}
  else{for(auto&a:b)a=m.red(move(a));h=m.red(move(h));}
  Comp c(m,b[s]);
  while(2*lo<=deg(f)){
   int end=lo+s-1,hi=min(end,deg(f)/2);vector<P>v(4*(hi-lo+1)+4);tree(v,1,lo,hi,m,h,b,end);
   P g=gd(f,v[1]);if(deg(g)>0){f=quo(f,g);split(v,move(g),1,lo,hi);}
   lo=end+1;if(2*lo>deg(f))break;h=c.apply(h);
   if(3*deg(f)<2*m.n)break;
  }
 }
 if(deg(f)>0)out.push_back(move(f));
}
int main(){
 int n;assert(scanf("%d",&n)==1);P f(n+1);for(auto&v:f)assert(scanf("%u",&v)==1);
 f=mon(f);P d(n);for(int j=1;j<=n;j++)d[j-1]=j%Q*f[j]%Q;trim(d);
 if(deg(gd(f,d))>0){puts("R");return 0;}
 factor(f);P chk={1};for(auto&a:out){chk=mul(chk,a);for(auto v:a)printf("%u ",v);puts("");}assert(chk==f);
}
'''

@lru_cache(None)
def phi(n):
    if n == 1:
        return [-1, 1]
    N = int(sp.totient(n))
    a = [1] + [0]*N
    for d in map(int, sp.divisors(n)):
        mu = sp.mobius(n//d)
        if mu == 1:
            for j in range(N,d-1,-1): a[j] -= a[j-d]
        elif mu == -1:
            for j in range(d,N+1): a[j] += a[j-d]
    return a

def divide(f,g):
    r = f[:]
    q = [0]*max(0,len(f)-len(g)+1)
    terms = [(i,c) for i,c in enumerate(g) if c]
    for j in reversed(range(len(q))):
        q[j] = a = r[j+len(g)-1]
        if a:
            for i,c in terms: r[j+i] -= a*c
    return None if any(r) else q

def strip(p):
    S = [a+b for a,b in zip(phi(35*p),phi(39*p),strict=True)]
    N = len(S)-1
    assert 2*N*N < prod((2,3,5,7,11,13,17,19,23,29))
    limit, center = 7*N, 24*(p+1)
    A,B = phi(35),phi(39)
    aa,bb,ab = (np.convolve(a,b) for a,b in ((A,A),(B,B),(A,B)))
    h = np.zeros(center+1,dtype=np.int64)
    for u,v,c in ((aa,bb,1),(bb,aa,1),(ab,ab,2)):
        for i,a in enumerate(u):
            if a: np.add.at(h,abs(p*i+np.arange(len(v))-center),c*a*v)
    tr = np.zeros(limit+1,dtype=np.int64)
    tr[1:] = h[0]
    for k in range(1,len(h)): tr[k] += h[k::k].sum()
    tr *= np.arange(limit+1)
    for r in sp.primerange(2,limit+1): tr[r::r] -= tr[1:limit//r+1].copy()
    assert min(tr) >= 0
    removed = []
    for d in map(int,np.flatnonzero(tr[1:]==0)+1):
        g = phi(d)
        while (q := divide(S,g)) is not None:
            S = q
            removed.append(d)
    assert S == S[::-1] and gcd(*S) == 1
    return S,removed

def trace(a,l):
    h = (len(a)-1)//2
    prev,cur = np.array([2],np.int32), np.array([0,1],np.int32)
    ans = np.zeros(h+1,np.int32)
    ans[0] = a[h]%l
    for k in range(1,h+1):
        if a[h+k]%l: ans[:k+1] = (ans[:k+1]+(a[h+k]%l)*cur)%l
        if k<h:
            nex = np.zeros(k+2,np.int32)
            nex[1:] = cur
            nex[:k] = (nex[:k]-prev)%l
            prev,cur = cur,nex
    return ans.tolist()

def rem(a,b,l):
    a = a[:]
    iv = pow(b[-1],-1,l)
    for j in range(len(a)-len(b),-1,-1):
        c = a[j+len(b)-1]*iv%l
        if c:
            for i,v in enumerate(b): a[j+i] = (a[j+i]-c*v)%l
    a = a[:len(b)-1]
    while a and not a[-1]: a.pop()
    return a

def res(a,b,l):
    v = 1
    while len(b)>1:
        m,n = len(a)-1,len(b)-1
        r = rem(a,b,l)
        if not r: return 0
        v = v*(-1 if m*n%2 else 1)*pow(b[-1],m+1-len(r),l)%l
        a,b = b,r
    return v*pow(b[0],len(a)-1,l)%l if b else 0

def ev(g,t,l):
    v = 0
    for c in reversed(g): v = (t*v+c)%l
    return v

def orders(p):
    ds = []
    for d in map(int,sp.divisors(p-1)):
        m = d if d%2 else d//2
        if d not in (35,39) and m>1 and m%2 and sp.n_order(2,m)==sp.totient(m):
            ds.append(d)
    return ds

with tempfile.TemporaryDirectory() as td:
    W = Path(td)
    (W/"f.cc").write_text(cpp)
    @lru_cache(None)
    def binary(l):
        exe = W/str(l)
        subprocess.run(["g++","-O3","-march=native","-std=c++17",f"-DQ={l}",str(W/"f.cc"),"-lgmp","-o",str(exe)],check=True)
        return exe

    def sieve(R,p,l,timeout):
        H = trace(R,l)
        z = subprocess.run([str(binary(l))],input=str(len(H)-1)+"\n"+" ".join(map(str,H)),
                           capture_output=True,text=True,timeout=timeout,check=True)
        if z.stdout.startswith("R"): return None
        fs = sorted((list(map(int,s.split())) for s in z.stdout.splitlines()),key=lambda g:(len(g),g))
        deg = [len(g)-1 for g in fs]
        assert sum(deg)==len(H)-1 and H[-1]==2
        a,b = sum(R),sum(R[::2])-sum(R[1::2])
        assert a in (1,2) and b in (1,2)
        u = [ev(g,2,l) for g in fs]
        v = [(-1)**k*ev(g,-2,l)%l for k,g in zip(deg,fs)]
        mirror_excluded = 2 in (a,b) or any(pow((-1)**k*x*y%l,(l-1)//2,l)==l-1 for k,x,y in zip(deg,u,v))
        if len(fs)>21: return None
        masks = np.arange(1,(1<<len(fs))-1,dtype=np.int64)
        counts = [len(masks)]
        labels = []
        def select(name,col,allowed):
            nonlocal masks
            t = np.ones(len(masks),dtype=np.int64)
            for i,c in enumerate(col):
                idx = ((masks>>i)&1).astype(bool)
                t[idx] = (t[idx]*c)%l
            masks = masks[np.isin(t,list(allowed))]
            counts.append(len(masks))
            labels.append(name)
        select("+1",u,{1,a})
        select("-1",v,{1,b})
        for d in orders(p):
            if not len(masks): break
            h = trace(phi(d),l)
            select(d,[pow(res(h,rem(g,h,l),l),2,l) for g in fs],{1,pow(2,len(phi(d))-1,l)})
        # At orders 3,4,6 every p>13 acts as +/-1, so S at the root of
        # unity equals 2. The corresponding integer trace values divide 2.
        for t in (0,-1,1):
            if not len(masks): break
            select(("trace",t),[ev(g,t,l) for g in fs],{1,2,l-1,l-2})
        DD = {sum(k for i,k in enumerate(deg) if int(m)>>i&1) for m in masks}
        print("p",p,"ell",l,"partition",deg,"filters",labels,"counts",counts,flush=True)
        return DD,mirror_excluded

    deadline = start+284
    done,pending = [],[]
    for p in sp.primerange(743,998):
        if time.monotonic()+7>=deadline: break
        R,removed = strip(p)
        print("strip",p,removed,"degree",len(R)-1,flush=True)
        common,flag = None,False
        for ell in (47,101,17):
            left = deadline-time.monotonic()
            if left<5: break
            try:
                ans = sieve(R,p,ell,min(80,left-3))
            except subprocess.TimeoutExpired:
                print("timeout",p,ell,flush=True)
                continue
            if ans is None: continue
            D,b = ans
            common = D if common is None else common&D
            flag |= b
            if not common and flag:
                done.append(p)
                break
        if p not in done: pending.append(p)
    print("CERTIFIED",done,"PENDING among attempted",pending,flush=True)
```
