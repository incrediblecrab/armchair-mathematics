```python
import ctypes as C
import math, os, subprocess, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import numpy as np
from sympy import isprime

start = time.monotonic()
src = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using U=uint32_t; using W=uint64_t; using V=std::vector<U>;
struct E {
 U p,ni,one,sc[14],sv[14]; V w[2][14],v[2][14];
 U red(U x)const{return std::min(x,x-p);}
 U add(U x,U y)const{return red(x+y);}
 U sub(U x,U y)const{return red(x+p-y);}
 U mt(U a,U b)const{W t=W(a)*b;U m=U(t)*ni;return red(U((t+W(m)*p)>>32));}
 U form(U x)const{return (W(x)<<32)%p;}
 U sh(U a,U b,U q)const{return red(a*b-U((W(a)*q)>>32)*p);}
 U pw(U x,U n)const{U r=1;for(;n;n>>=1,x=W(x)*x%p)if(n&1)r=W(r)*x%p;return r;}
 E(U P,U root):p(P){
  U z=1;for(int i=0;i<5;i++)z*=2-p*z;ni=-z;one=form(1);
  for(int s=0;s<=13;s++){int h=(1<<s)/2;sc[s]=pw(1<<s,p-2);sv[s]=(W(sc[s])<<32)/p;
   for(int d=0;d<2;d++){U t=pw(root,8192/(1<<s));if(d)t=pw(t,p-2);U a=1;
    for(int j=0;j<h;j++){w[d][s].push_back(a);v[d][s].push_back((W(a)<<32)/p);a=W(a)*t%p;}}}}
 void tr(V&A,int lg,bool inv)const{
  for(int e=0;e<lg;e++){int s=inv?1+e:lg-e,h=1<<(s-1);
   const U*t=w[inv][s].data(),*u=v[inv][s].data();
   for(int i=0;i<(1<<lg);i+=2*h){U*a=A.data()+i,*b=a+h;
    if(!inv){for(int j=0;j<h;j++){U x=a[j],y=b[j];a[j]=add(x,y);b[j]=sh(sub(x,y),t[j],u[j]);}}
    else{for(int j=0;j<h;j++){U x=a[j],y=sh(b[j],t[j],u[j]);a[j]=add(x,y);b[j]=sub(x,y);}}}}}
 V mul(const V&a,const V&b,int m)const{
  int an=std::min(m,int(a.size())),bn=std::min(m,int(b.size()));V r(m);
  if(m<=24||std::min(an,bn)<=3){
   for(int i=0;i<an;i++)for(int j=0;j<std::min(bn,m-i);j++)r[i+j]=add(r[i+j],mt(a[i],b[j]));return r;}
  int lg=0;while((1<<lg)<an+bn-1)lg++;int z=1<<lg;V A(z);
  std::copy_n(a.begin(),an,A.begin());tr(A,lg,false);
  if(&a==&b){for(int i=0;i<z;i++)A[i]=mt(A[i],A[i]);}
  else{V B(z);std::copy_n(b.begin(),bn,B.begin());tr(B,lg,false);for(int i=0;i<z;i++)A[i]=mt(A[i],B[i]);}
  tr(A,lg,true);for(int i=0;i<std::min(m,z);i++)r[i]=sh(A[i],sc[lg],sv[lg]);return r;}
 V rec(const V&a,int n)const{V b(1,one);while(int(b.size())<n){
  int m=std::min(n,2*int(b.size()));V d=mul(a,b,m);for(auto&x:d)x=sub(0,x);
  d[0]=add(add(one,one),d[0]);b=mul(b,d,m);}return b;}
 // Solve y=q+D*y by blocks. Kernel s maps an earlier block i into block i+s.
 V solve(const V&q,const V&a,int k,int m,int B)const{
  int Z=2*B,lg=__builtin_ctz(Z),nb=(m+B-1)/B;
  std::vector<V>K(nb),Y(nb); V G,y(m);
  auto D=[&](int t)->U{return t>=k&&t<m?a[t-k]:0;};
  for(int s=1;s<nb;s++)if((s+1)*B>k){
   K[s].resize(Z);for(int z=0;z<Z;z++)K[s][z]=D(s*B+(z<B?z:z-Z));
   tr(K[s],lg,false);}
  if(k<B){V d(B);d[0]=one;for(int z=k;z<B;z++)d[z]=sub(0,D(z));
   G=rec(d,B);G.resize(Z);tr(G,lg,false);}
  for(int j=0;j<nb;j++){
   V t(Z);bool used=false;
   for(int i=0;i<j;i++)if(!K[j-i].empty()){
    const U*X=Y[i].data(),*A=K[j-i].data();
    for(int z=0;z<Z;z++)t[z]=add(t[z],mt(X[z],A[z]));used=true;}
   if(used){tr(t,lg,true);for(int z=0;z<B;z++)t[z]=sh(t[z],sc[lg],sv[lg]);}
   int h=std::min(B,m-j*B);for(int z=0;z<h;z++)t[z]=add(t[z],q[j*B+z]);
   if(!G.empty()){std::fill(t.begin()+B,t.end(),0);tr(t,lg,false);
    for(int z=0;z<Z;z++)t[z]=mt(t[z],G[z]);tr(t,lg,true);
    for(int z=0;z<h;z++)t[z]=sh(t[z],sc[lg],sv[lg]);}
   std::copy_n(t.begin(),h,y.begin()+j*B);
   if(j+1<nb){std::fill(t.begin()+B,t.end(),0);tr(t,lg,false);Y[j].swap(t);}
  }return y;}
};
extern "C" int run(int N,int K,U p,U root,int B,U*out){
 E e(p,root);V fac(N+1,e.one),f=fac,I(N+1),J(N),F(N+1);
 for(int i=1;i<=N;i++)fac[i]=e.mt(fac[i-1],e.form(i));
 f[N]=e.form(e.pw(e.mt(fac[N],1),p-2));for(int i=N;i;i--)f[i-1]=e.mt(f[i],e.form(i));
 for(int i=0;i<=N;i++){I[i]=e.mt(f[i],f[i]);if(i<N)J[i]=e.mt(f[i],f[i+1]);}
 V q=e.mul(J,e.rec(I,N),N),old(N),h(I.begin()+1,I.end());old[0]=F[0]=e.one;
 U fac2=e.mt(fac[N],fac[N]);
 for(int k=1;k<=K;k++){
  int m=N-k+1;V diff=e.mul(F,h,m);
  out[k]=e.mt(e.mt(diff[m-1],fac2),1);
  for(int i=0;i<m;i++)F[k+i]=e.add(F[k+i],diff[i]);
  if(F[k]!=f[k])return -k;if(k==K)break;
  V a=e.mul(q,q,m),H(m),b=q;for(int i=0;i<m;i++)H[i]=e.sub(h[i],a[i]);
  if(k<m){V t=e.mul(h,a,m-k);for(int i=k;i<m;i++)H[i]=e.sub(H[i],t[i-k]);
   if(B)b=e.solve(q,a,k,m,B);
   else for(int s=k;s<m;s*=2){V z=e.mul(b,a,m-s);for(int i=s;i<m;i++)b[i]=e.add(b[i],z[i-s]);
    if(2*s<m)a=e.mul(a,a,m-2*s);}}
  U fk=e.form(k);if(H[0]||e.mt(fk,b[0])!=old[0])return -k;
  for(int i=1;i<m;i++)b[i-1]=e.sub(e.mt(fk,b[i]),old[i]);
  b.resize(m-1);old.swap(q);q.swap(b);h.assign(H.begin()+1,H.end());
 }return 0;}
'''
tmp=TemporaryDirectory(dir=".")
w=Path(tmp.name).resolve()
(w/"t.cpp").write_text(src)
subprocess.run(["g++","-O3","-march=native","-shared","-fPIC",str(w/"t.cpp"),"-o",str(w/"t.so")],check=True)
fn=C.CDLL(str(w/"t.so")).run
fn.argtypes=[C.c_int,C.c_int,C.c_uint32,C.c_uint32,C.c_int,np.ctypeslib.ndpointer(np.uint32,flags="C_CONTIGUOUS")]

def spec(n):
    l=1+math.isqrt(4*n-1);u=math.isqrt(math.isqrt(n**3));d=(n-1).bit_length()+2
    return l,u,d,l-d-1,u+d+1

def prime_list(n):
    f=math.factorial(n);M=1;p=(1<<30)+1;out=[]
    while M<=f:
        p-=8192
        while not isprime(p):p-=8192
        g=2
        while pow(g,(p-1)//2,p)==1:g+=1
        out.append((p,pow(g,(p-1)//8192,p)));M*=p
    return out

def run(n,K,B,pr):
    p,r=pr
    a=np.zeros(K+1,np.uint32)
    err=fn(n,K,p,r,B,a)
    assert err==0,(n,K,B,p,err)
    return a

def scan(n,a):
    l,u,D,b,e=spec(n);Q=1<<768;cd=lambda z,y:-(-z//y)
    assert len(a)==e-b+1 and min(a)>0 and max(a)<=math.factorial(n)
    xy=[(Q*z*v,y*y) for z,y,v in zip(a,a[1:],a[2:])]
    lo=[z//y for z,y in xy];hi=[cd(z,y) for z,y in xy]
    left=b+1;cnt=[];args=[];sample=[]
    for j in range(D+1):
        assert max(hi)<Q,("positivity unresolved",n,j,left+hi.index(max(hi)))
        L,H=lo[l-left:u-left+1],hi[l-left:u-left+1]
        below=sum(8*h>3*Q for h in H);assert below==sum(8*v>3*Q for v in L)
        t=H.index(max(H));assert all(z==t or H[z]<L[t] for z in range(len(H)))
        if j==0 or (not below and cnt[-1]) or j==D:
            fl=10**12*Q//max(H);assert fl==10**12*Q//max(L)
            sample.append((j,l+t,fl))
        cnt.append(below);args.append(l+t)
        if j<D:
            lo,hi=(
             [c*c*(Q-h0)*(Q-h2)//(Q*(Q-c)**2) for c,h0,h2 in zip(lo[1:-1],hi,hi[2:])],
             [cd(c*c*(Q-l0)*(Q-l2),Q*(Q-c)**2) for c,l0,l2 in zip(hi[1:-1],lo,lo[2:])])
            left+=1
    print("scan",n,(l,u),"depth",D,"below 8/3",cnt,"argmins",args,
          "(j,k,floor(1e12 min R))",sample,flush=True)

def experiment(n):
    l,u,D,b,K=spec(n);pr=prime_list(n)
    t0=time.monotonic()
    ref=run(n,K,0,pr[0])
    timings=[]
    for B in (128,256,512):
        t=time.monotonic();z=run(n,K,B,pr[0]);dt=time.monotonic()-t
        assert np.array_equal(ref,z)
        timings.append((dt,B))
    B=min(timings)[1]
    worker_cap=min(4,len(os.sched_getaffinity(0)))
    cache={pr[0]:ref}
    ptime=[]
    for nw in sorted({1,min(2,worker_cap),worker_cap}):
        batch=pr[len(cache):len(cache)+3*nw]
        t=time.monotonic()
        with ThreadPoolExecutor(nw) as pool:
            z=list(pool.map(lambda p:run(n,K,B,p),batch))
        ptime.append(((time.monotonic()-t)/len(batch),nw));cache.update(zip(batch,z))
    sec,nw=min(ptime)
    print("row",n,"primes",len(pr),"block timings",timings,"throughputs sec/prime",ptime,
          "projected remaining seconds",round(sec*(len(pr)-len(cache)),1),flush=True)
    if n==4096 and time.monotonic()-start+sec*(len(pr)-len(cache))+8>287:
        print("4096 deferred to a dedicated run; best B,workers:",B,nw,flush=True)
        return
    a=[0]*(K-b+1);M=1;catalan=math.comb(2*n,n)//(n+1)-1
    def job(prime):
        return cache[prime] if prime in cache else run(n,K,B,prime)
    with ThreadPoolExecutor(nw) as pool:
        for (p,r),z in zip(pr,pool.map(job,pr)):
            assert int(z[1])==1 and int(z[2])==catalan%p
            iv=pow(M,-1,p)
            for i,v in enumerate(a):
                a[i]=v+M*(((int(z[b+i])-v)*iv)%p)
            M*=p
    assert M>math.factorial(n)
    print("CRT",n,len(pr),"primes",M.bit_length(),"bits",round(time.monotonic()-t0,1),"s",flush=True)
    scan(n,a)

assert run(8,8,4,prime_list(8)[0]).tolist()==[0,1,1429,14337,17557,6105,841,49,1]
experiment(2048)
experiment(4096)
tmp.cleanup()
```
