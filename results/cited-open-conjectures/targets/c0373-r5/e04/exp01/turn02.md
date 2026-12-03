```python
import ctypes as C
import math, os, pickle, subprocess, tempfile, time
from pathlib import Path
import numpy as np
from sympy import isprime

work = Path(tempfile.mkdtemp(prefix="lis_toda_", dir=".")).resolve()
print("work:", work, flush=True)
src = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
#include <cassert>
using U=uint32_t; using W=uint64_t; using V=std::vector<U>;
struct Engine {
    U p, neginv, one;
    V tw[2][14], tq[2][14]; U scales[14], sq[14];
    U red(U x) const {return std::min(x,x-p);}
    U add(U x,U y) const {return red(x+y);}
    U sub(U x,U y) const {return red(x+p-y);}
    U mont(U a,U b) const {W t=W(a)*b; U m=U(t)*neginv;return red(U((t+W(m)*p)>>32));}
    U form(U x) const {return (W(x)<<32)%p;}
    U sh(U a,U b,U q) const {return red(a*b-U((W(a)*q)>>32)*p);}
    U powm(U a,U n) const {U r=1;for(;n;n>>=1,a=W(a)*a%p) if(n&1) r=W(r)*a%p;return r;}
    Engine(U P,U root):p(P){
        U z=1;for(int i=0;i<5;i++)z*=2-p*z;
        neginv=-z;one=form(1);
        for(int s=0;s<=13;s++){
            int h=(1<<s)/2;
            scales[s]=powm(1<<s,p-2);sq[s]=(W(scales[s])<<32)/p;
            for(int d=0;d<2;d++){
                U w=powm(root,8192/(1<<s)); if(d) w=powm(w,p-2);
                U v=1;for(int j=0;j<h;j++){tw[d][s].push_back(v);
                    tq[d][s].push_back((W(v)<<32)/p);v=W(v)*w%p;}
            }
        }
    }
    void trans(V &v,int lg,bool inv)const{
        int n=1<<lg;
        for(int e=0;e<lg;e++){
            int s=inv?1+e:lg-e,h=1<<(s-1);
            const U *w=tw[inv][s].data(),*q=tq[inv][s].data();
            for(int i=0;i<n;i+=2*h){
                U *a=v.data()+i,*b=a+h;
                if(!inv){for(int j=0;j<h;j++){
                    U x=a[j],y=b[j];a[j]=add(x,y);b[j]=sh(sub(x,y),w[j],q[j]);
                }}else{for(int j=0;j<h;j++){
                    U x=a[j],y=sh(b[j],w[j],q[j]);a[j]=add(x,y);b[j]=sub(x,y);
                }}
            }
        }
    }
    V mul(const V &a,const V &b,int m)const{
        int an=std::min(m,int(a.size())),bn=std::min(m,int(b.size()));
        V r(m);
        if(m<=24 || std::min(an,bn)<=3){
            for(int i=0;i<an;i++)for(int j=0;j<std::min(bn,m-i);j++)
                r[i+j]=add(r[i+j],mont(a[i],b[j]));
            return r;
        }
        int lg=0;while((1<<lg)<an+bn-1)lg++;
        int z=1<<lg;V A(z);std::copy_n(a.begin(),an,A.begin());trans(A,lg,false);
        if(&a==&b) {for(int i=0;i<z;i++)A[i]=mont(A[i],A[i]);}
        else {V B(z);std::copy_n(b.begin(),bn,B.begin());trans(B,lg,false);
            for(int i=0;i<z;i++)A[i]=mont(A[i],B[i]);}
        trans(A,lg,true);
        for(int i=0;i<std::min(m,z);i++)r[i]=sh(A[i],scales[lg],sq[lg]);
        return r;
    }
    V recip(const V &a,int n)const{
        V b(1,one);
        while(int(b.size())<n){
            int m=std::min(n,2*int(b.size()));V d=mul(a,b,m);
            for(auto &x:d)x=sub(0,x);
            d[0]=add(add(one,one),d[0]);b=mul(b,d,m);
        }return b;
    }
};
extern "C" int run(int N,int K,U p,U root,int nr,const int *ns,U *out){
    Engine e(p,root);
    V fac(N+1,e.one),f(N+1,e.one),I(N+1),J(N),F(N+1);
    for(int i=1;i<=N;i++)fac[i]=e.mont(fac[i-1],e.form(i));
    f[N]=e.form(e.powm(e.mont(fac[N],1),p-2));
    for(int i=N;i;i--)f[i-1]=e.mont(f[i],e.form(i));
    for(int i=0;i<=N;i++){I[i]=e.mont(f[i],f[i]);if(i<N)J[i]=e.mont(f[i],f[i+1]);}
    V q=e.mul(J,e.recip(I,N),N),old(N),h(I.begin()+1,I.end());
    old[0]=e.one;F[0]=e.one;
    for(int k=1;k<=K;k++){
        int m=N-k+1;
        V diff=e.mul(F,h,m);
        for(int r=0;r<nr;r++)if(ns[r]>=k){
            int n=ns[r];out[r*(K+1)+k]=e.mont(e.mont(diff[n-k],e.mont(fac[n],fac[n])),1);
        }
        // Every F_s agrees with exp(t) through degree s.
        for(int i=0;i<m;i++)F[k+i]=e.add(F[k+i],diff[i]);
        if(F[k]!=f[k])return -k;
        if(k==K)break;
        V a=e.mul(q,q,m),H(m),b=q;
        for(int i=0;i<m;i++)H[i]=e.sub(h[i],a[i]);
        if(k<m){
            V t=e.mul(h,a,m-k);
            for(int i=k;i<m;i++)H[i]=e.sub(H[i],t[i-k]);
            for(int s=k;s<m;s*=2){
                V z=e.mul(b,a,m-s);
                for(int i=s;i<m;i++)b[i]=e.add(b[i],z[i-s]);
                if(2*s<m)a=e.mul(a,a,m-2*s);
            }
        }
        U fk=e.form(k);
        if(H[0] || e.mont(fk,b[0])!=old[0])return -k;
        old.swap(q);q.resize(m-1);h.resize(m-1);
        for(int i=1;i<m;i++){q[i-1]=e.sub(e.mont(fk,b[i]),old[i]);h[i-1]=H[i];}
    }return 0;
}
'''
(work/"t.cpp").write_text(src)
subprocess.run(["g++","-O3","-march=native","-std=c++17","-shared","-fPIC",
                str(work/"t.cpp"),"-o",str(work/"t.so")],check=True)
driver = r'''
import ctypes as C
import math, pickle, time
from pathlib import Path
import numpy as np
from sympy import isprime
here=Path(__file__).resolve().parent
fn=C.CDLL(str(here/"t.so")).run
ip=np.ctypeslib.ndpointer(dtype=np.int32, flags="C_CONTIGUOUS")
up=np.ctypeslib.ndpointer(dtype=np.uint32, flags="C_CONTIGUOUS")
fn.argtypes=[C.c_int,C.c_int,C.c_uint32,C.c_uint32,C.c_int,ip,up]
def spec(n):
    l=math.isqrt(4*n-1)+1; u=math.isqrt(math.isqrt(n**3))
    j=(n-1).bit_length()+2
    return l,u,j,l-j-1,u+j+1
def prime_after(p):
    p-=8192
    while not isprime(p):p-=8192
    g=2
    while pow(g,(p-1)//2,p)==1:g+=1
    return p,pow(g,(p-1)//8192,p)
def go(ns,seconds):
    N=max(ns);K=max(spec(n)[4] for n in ns)
    dest=here/("crt%d.pkl"%N)
    if dest.exists():
        p,M,count,rows=pickle.loads(dest.read_bytes())
    else:
        p=(1<<30)+1;M=1;count=0;rows={n:[0]*(spec(n)[4]+1) for n in ns}
    ns32=np.array(ns,dtype=np.int32);out=np.zeros((len(ns),K+1),dtype=np.uint32)
    facts={n:math.factorial(n) for n in ns}
    cats={n:math.comb(2*n,n)//(n+1)-1 for n in ns}
    start=time.monotonic();c0=count
    while M<=facts[N] and (count==c0 or time.monotonic()-start<seconds):
        p,r=prime_after(p)
        err=fn(N,K,p,r,len(ns),ns32,out)
        assert not err,(N,p,err)
        inv=pow(M,-1,p)
        for t,n in enumerate(ns):
            assert out[t,1]==1 and int(out[t,2])==cats[n]%p
            a=rows[n]
            if M>facts[n]:continue
            for k in range(spec(n)[3],len(a)):
                a[k]+=M*(((int(out[t,k])-a[k])*inv)%p)
        M*=p;count+=1
    dest.write_bytes(pickle.dumps((p,M,count,rows)))
    print("CRT",N,count,M.bit_length(),"/",facts[N].bit_length(),
          "bits; seconds per prime",round((time.monotonic()-start)/(count-c0),4) if count>c0 else 0,flush=True)
    for n in ns:
        if M>facts[n]:scan(n,rows[n])
def scan(n,a):
    l,u,D,b,e=spec(n);Q=1<<512
    assert min(a[b:])>0 and max(a[b:])<=math.factorial(n)
    cd=lambda x,y:-(-x//y)
    x=[Q*a[k-1]*a[k+1] for k in range(b+1,e)]
    y=[a[k]**2 for k in range(b+1,e)]
    lo=[v//w for v,w in zip(x,y)];hi=[cd(v,w) for v,w in zip(x,y)]
    left=b+1;first=None;counts=[];args=[];mins=[]
    for j in range(D+1):
        assert max(hi)<Q,("possible loss of positivity",n,left+hi.index(max(hi)),j)
        L=lo[l-left:u-left+1];H=hi[l-left:u-left+1]
        below=sum(8*h>3*Q for h in H);assert below==sum(8*v>3*Q for v in L)
        counts.append(below)
        t=H.index(max(H));assert all(z==t or H[z]<L[t] for z in range(len(H)))
        args.append(l+t)
        if j==0 or (below==0 and first is None):
            f=10**12*Q//max(H);assert f==10**12*Q//max(L)
            mins.append((j,l+t,f))
        if not below and first is None:first=j
        if j<D:
            lo,hi=(
                [c*c*(Q-h0)*(Q-h2)//(Q*(Q-c)**2) for c,h0,h2 in zip(lo[1:-1],hi,hi[2:])],
                [cd(c*c*(Q-l0)*(Q-l2),Q*(Q-c)**2) for c,l0,l2 in zip(hi[1:-1],lo,lo[2:])])
            left+=1
    print("scan",n,(l,u),"depth",D,"unprotected per depth",counts,
          "argmins",args,"(j,k,floor(1e12 min R))",mins,flush=True)
'''
(work/"driver.py").write_text(driver)
scope={"__file__":str(work/"driver.py")}
exec(compile(driver,scope["__file__"],"exec"),scope)
begin=time.monotonic()
scope["go"]([729,1024],85)
scope["go"]([2048],min(50,max(3,180-(time.monotonic()-begin))))
scope["go"]([4096],min(85,max(3,240-(time.monotonic()-begin))))
```
