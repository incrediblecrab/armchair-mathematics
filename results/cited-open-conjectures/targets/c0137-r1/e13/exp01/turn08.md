```python
import subprocess
import tempfile
import time
from functools import lru_cache
from math import gcd
from pathlib import Path

import numpy as np
import sympy as sp

start = time.monotonic()
cpp = r'''
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <random>
#include <vector>
#include <gmp.h>
using namespace std;
using P=vector<unsigned>;
int deg(const P&a){return int(a.size())-1;}
void trim(P&a){while(a.size()&&!a.back())a.pop_back();}
unsigned inv(unsigned a){assert(a);unsigned r=1;for(int e=Q-2;e;e/=2,a=a*a%Q)if(e&1)r=r*a%Q;return r;}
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
  size_t n;mpz_export(c.data(),&n,-1,4,0,0,x);assert(n<=c.size());mpz_clears(x,y,nullptr);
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
    N = int(sp.totient(n))
    a = [1] + [0]*N
    for d in map(int, sp.divisors(n)):
        mu = sp.mobius(n//d)
        if mu == 1:
            for i in range(N,d-1,-1): a[i] -= a[i-d]
        elif mu == -1:
            for i in range(d,N+1): a[i] += a[i-d]
    return a

def trace(a,q):
    h = (len(a)-1)//2
    assert a == a[::-1] and len(a) == 2*h+1
    prev,cur = np.array([2],np.int32), np.array([0,1],np.int32)
    ans = np.zeros(h+1,np.int32)
    ans[0] = a[h]%q
    for k in range(1,h+1):
        if a[h+k]%q: ans[:k+1] = (ans[:k+1]+(a[h+k]%q)*cur)%q
        if k<h:
            nex = np.zeros(k+2,np.int32)
            nex[1:] = cur
            nex[:k] = (nex[:k]-prev)%q
            prev,cur = cur,nex
    return ans.tolist()

def traceval(a,t):
    h = (len(a)-1)//2
    v,prev,cur = a[h],2,t
    for i in range(1,h+1):
        v += a[h+i]*cur
        prev,cur = cur,t*cur-prev
    return v

def ev(g,t,q):
    v = 0
    for c in reversed(g): v = (v*t+c)%q
    return v

def rem(a,b,q):
    a = a[:]
    iv = pow(b[-1],-1,q)
    for j in range(len(a)-len(b),-1,-1):
        v = a[j+len(b)-1]*iv%q
        if v:
            for i,c in enumerate(b): a[j+i] = (a[j+i]-v*c)%q
    a = a[:len(b)-1]
    while a and not a[-1]: a.pop()
    return a

def res(a,b,q):
    v = 1
    while len(b)>1:
        m,n = len(a)-1,len(b)-1
        r = rem(a,b,q)
        if not r: return 0
        v = v*(-1 if m*n%2 else 1)*pow(b[-1],m+1-len(r),q)%q
        a,b = b,r
    return v*pow(b[0],len(a)-1,q)%q if b else 0

def orders(p):
    for d in map(int,sp.divisors(p-1)):
        m = d if d%2 else d//2
        if d not in (35,39) and m>1 and m%2 and sp.n_order(2,m)==sp.totient(m):
            yield d

with tempfile.TemporaryDirectory() as td:
    W = Path(td)
    (W/"factor.cc").write_text(cpp)
    @lru_cache(None)
    def binary(q):
        exe = W/str(q)
        subprocess.run(["g++","-O3","-march=native","-std=c++17",f"-DQ={q}",
                        str(W/"factor.cc"),"-lgmp","-o",str(exe)],check=True)
        return exe

    def sieve(S,p,q,deadline):
        H = trace(S,q)
        exe = binary(q)
        left = deadline-time.monotonic()
        if left <= 2: return None
        z = subprocess.run([str(exe)],input=f"{len(H)-1}\n"+" ".join(map(str,H)),
                           text=True,capture_output=True,check=True,timeout=min(100,left-1))
        if z.stdout.startswith("R"): return None
        fs = sorted((list(map(int,s.split())) for s in z.stdout.splitlines()),key=lambda g:(len(g),g))
        deg = [len(g)-1 for g in fs]
        assert sum(deg) == len(H)-1 and H[-1] == 2
        if len(fs)>21: return None
        masks = np.arange(1,(1<<len(fs))-1,dtype=np.int64)
        counts,labels = [len(masks)],[]
        def select(name,col,allowed):
            nonlocal masks
            t = np.ones(len(masks),dtype=np.int64)
            for i,c in enumerate(col):
                idx = ((masks>>i)&1).astype(bool)
                t[idx] = t[idx]*c%q
            masks = masks[np.isin(t,list(allowed))]
            counts.append(len(masks))
            labels.append(name)
        select("+1",[ev(g,2,q) for g in fs],{1,2})
        select("-1",[(-1)**k*ev(g,-2,q)%q for k,g in zip(deg,fs)],{1,2})
        for d in orders(p):
            if not len(masks): break
            h = trace(phi(d),q)
            select(d,[pow(res(h,rem(g,h,q),q),2,q) for g in fs],{1,pow(2,len(phi(d))-1,q)})
        for t in (0,-1,1):
            if not len(masks): break
            assert abs(traceval(S,t)) == 2
            select(("trace",t),[ev(g,t,q) for g in fs],{1,2,q-1,q-2})
        D = {sum(k for i,k in enumerate(deg) if int(m)>>i&1) for m in masks}
        print(p,q,"trace partition",deg,"filters",labels,"counts",counts,flush=True)
        return D

    done,pending = [],[]
    deadline = start+284
    for p in sp.primerange(823,998):
        if time.monotonic()+5 >= deadline: break
        S = [a+b for a,b in zip(phi(35*p),phi(39*p),strict=True)]
        assert gcd(*S)==1 and S[-1]==2 and S[0]==sum(S)==sum(S[::2])-sum(S[1::2])==2
        common = None
        for ell in (47,101,17):
            if time.monotonic()+3 >= deadline: break
            try:
                D = sieve(S,p,ell,deadline)
            except subprocess.TimeoutExpired:
                print("timeout",p,ell,flush=True)
                continue
            if D is None: continue
            common = D if common is None else common&D
            if not common:
                # The full trace is irreducible; S(1)=2 excludes a reciprocal
                # pair. Thus S is itself irreducible and, being primitive with
                # leading coefficient 2, its cyclotomic part is exactly 1.
                done.append(p)
                break
        if p not in done: pending.append(p)
    print("CERTIFIED (empty cyclotomic removal)",done,"PENDING among attempted",pending,flush=True)
```
