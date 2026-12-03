```python
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes as C, subprocess, math, time, zlib, base64
import numpy as np
from sympy import isprime

src=r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using U=uint32_t;using W=uint64_t;using V=std::vector<U>;
struct E{
 U p,ni,one;V w[2][14],v[2][14];U sc[14],sv[14];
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
};
extern "C" int run(int N,int K,U p,U root,int nr,const int*ns,U*out){
 E e(p,root);V fac(N+1,e.one),f=fac,I(N+1),J(N),F(N+1);
 for(int i=1;i<=N;i++)fac[i]=e.mt(fac[i-1],e.form(i));
 f[N]=e.form(e.pw(e.mt(fac[N],1),p-2));for(int i=N;i;i--)f[i-1]=e.mt(f[i],e.form(i));
 for(int i=0;i<=N;i++){I[i]=e.mt(f[i],f[i]);if(i<N)J[i]=e.mt(f[i],f[i+1]);}
 V q=e.mul(J,e.rec(I,N),N),old(N),h(I.begin()+1,I.end());old[0]=F[0]=e.one;
 for(int k=1;k<=K;k++){
 int m=N-k+1;V diff=e.mul(F,h,m);
 for(int r=0;r<nr;r++)if(ns[r]>=k){int n=ns[r];out[r*(K+1)+k]=e.mt(e.mt(diff[n-k],e.mt(fac[n],fac[n])),1);}
 for(int i=0;i<m;i++)F[k+i]=e.add(F[k+i],diff[i]);
 if(F[k]!=f[k])return -k;if(k==K)break;
 V a=e.mul(q,q,m),H(m),b=q;for(int i=0;i<m;i++)H[i]=e.sub(h[i],a[i]);
 if(k<m){V t=e.mul(h,a,m-k);for(int i=k;i<m;i++)H[i]=e.sub(H[i],t[i-k]);
 for(int s=k;s<m;s*=2){V z=e.mul(b,a,m-s);for(int i=s;i<m;i++)b[i]=e.add(b[i],z[i-s]);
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
arr=lambda typ: np.ctypeslib.ndpointer(dtype=typ,flags="C_CONTIGUOUS")
fn.argtypes=[C.c_int,C.c_int,C.c_uint32,C.c_uint32,C.c_int,arr(np.int32),arr(np.uint32)]
def nextp(p):
    p-=8192
    while not isprime(p):p-=8192
    g=2
    while pow(g,(p-1)//2,p)==1:g+=1
    return p,pow(g,(p-1)//8192,p)
def spec(n):
    l=1+math.isqrt(4*n-1);u=math.isqrt(math.isqrt(n**3));d=(n-1).bit_length()+2
    return l,u,d,l-d-1,u+d+1
def run(ns,K,p,r):
    a=np.zeros((len(ns),K+1),np.uint32)
    err=fn(max(ns),K,p,r,len(ns),np.array(ns,dtype=np.int32),a)
    assert not err,(max(ns),p,err)
    return a
def scan(n,a):
    l,u,D,b,e=spec(n);Q=1<<768;cd=lambda x,y:-(-x//y)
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
def go(ns):
    N=max(ns);K=max(spec(n)[4] for n in ns);p=(1<<30)+1;M=1;count=0
    rows={n:[0]*(spec(n)[4]-spec(n)[3]+1) for n in ns}
    facts={n:math.factorial(n) for n in ns}
    cats={n:math.comb(2*n,n)//(n+1)-1 for n in ns}
    start=time.monotonic()
    while M<=facts[N]:
        p,r=nextp(p);out=run(ns,K,p,r);iv=pow(M,-1,p)
        for t,n in enumerate(ns):
            assert out[t,1]==1 and int(out[t,2])==cats[n]%p
            if M>facts[n]:continue
            a=rows[n];b=spec(n)[3]
            for i,z in enumerate(a):a[i]=z+M*(((int(out[t,b+i])-z)*iv)%p)
        M*=p;count+=1
        for n in ns:
            if M//p<=facts[n]<M:
                print("CRT",n,count,"primes",M.bit_length(),"bits",round(time.monotonic()-start,1),"s",flush=True)
                scan(n,rows[n])

p,r=nextp((1<<30)+1)
assert run([8],8,p,r)[0].tolist()==[0,1,1429,14337,17557,6105,841,49,1]
print("NTT recurrence cross-check passed",flush=True)
for n in [1024,2048,4096]:
    t=time.monotonic()
    out=run([n],spec(n)[4],p,r)[0]
    assert out[1]==1 and int(out[2])==(math.comb(2*n,n)//(n+1)-1)%p
    print("sec per prime",n,round(time.monotonic()-t,4),flush=True)
print("compressed backend for reuse:",base64.b85encode(zlib.compress(src.encode(),9)).decode(),flush=True)
go([729,1024])
tmp.cleanup()
```
