```python
import ctypes
import math
import pathlib
import tempfile
import subprocess
import time
import pickle
from decimal import Decimal, localcontext
from sympy import isprime

work = pathlib.Path(tempfile.mkdtemp(prefix="lis-block-", dir=".")).resolve()
print("workspace", work, flush=True)
src = work / "block.cpp"
src.write_text(r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using U=uint32_t;
using W=uint64_t;
using I=int64_t;

static U power(U x,U e,U p) {
    U y=1;
    while(e) { if(e&1)y=W(x)*y%p; x=W(x)*x%p; e>>=1; }
    return y;
}
static U add(U x,U y,U p) { U z=x+y; return z>=p?z-p:z; }
static U sub(U x,U y,U p) { return x>=y?x-y:x+p-y; }
static U mul(U x,U y,U yp,U p) {
    U q=(W(x)*yp)>>32;
    U z=x*y-q*p;
    return z>=p?z-p:z;
}
struct Transform {
    int D;
    U p,scale,scalep;
    std::vector<U> v,vp,u,up;
    Transform(int D,U p):D(D),p(p),v(D),vp(D),u(D),up(D) {
        U root=1;
        for(U g=2;power(root,D/2,p)==1;++g) root=power(g,(p-1)/D,p);
        for(int h=1;h<D;h*=2) {
            U a=power(root,D/(2*h),p),b=power(a,p-2,p),x=1,y=1;
            for(int j=0;j<h;++j) {
                v[h+j]=x; vp[h+j]=(W(x)<<32)/p;
                u[h+j]=y; up[h+j]=(W(y)<<32)/p;
                x=W(x)*a%p; y=W(y)*b%p;
            }
        }
        scale=power(D,p-2,p); scalep=(W(scale)<<32)/p;
    }
    void forward(U *x) const {
        for(int h=D/2;h;h/=2) for(int i=0;i<D;i+=2*h)
            for(int j=0;j<h;++j) {
                U a=x[i+j],b=x[i+h+j];
                x[i+j]=add(a,b,p);
                x[i+h+j]=mul(sub(a,b,p),v[h+j],vp[h+j],p);
            }
    }
    void inverse(U *x) const {
        for(int h=1;h<D;h*=2) for(int i=0;i<D;i+=2*h)
            for(int j=0;j<h;++j) {
                U a=x[i+j],b=mul(x[i+h+j],u[h+j],up[h+j],p);
                x[i+j]=add(a,b,p); x[i+h+j]=sub(a,b,p);
            }
        for(int i=0;i<D;++i)x[i]=mul(x[i],scale,scalep,p);
    }
};
extern "C" void counts(int N,int w,int B,U p,U *out) {
    int D=2*B,blocks=N/B+1,l=w+1;
    Transform ft(D,p);
    std::vector<U> inv(N+w+1),S(blocks*D),V(blocks*D),F(blocks*D);
    inv[1]=1;
    for(int j=2;j<=N+w;++j) inv[j]=p-W(p/j)*inv[p%j]%p;
    U seed=1;
    for(int j=1;j<=l;++j)seed=W(seed)*inv[j]%p;
    seed=W(seed)*seed%p*l%p;
    std::vector<W> aa(D),bb(D);
    std::vector<U> a(D),b(D),ca(B),cb(B),cf(B);
    U lastS=0,lastF=0,fac=1;
    for(int t=0;t<blocks;++t) {
        std::fill(aa.begin(),aa.end(),0);
        std::fill(bb.begin(),bb.end(),0);
        for(int h=1;h<t-h;++h) {
            const U *x=&S[h*D],*y=&S[(t-h)*D];
            const U *v=&V[h*D],*u=&V[(t-h)*D];
            for(int j=0;j<D;++j) { aa[j]+=W(x[j])*y[j]; bb[j]+=W(v[j])*u[j]; }
        }
        for(int j=0;j<D;++j) {
            W x=2*aa[j],y=2*bb[j];
            if(t && !(t&1)) {
                U s=S[(t/2)*D+j],v=V[(t/2)*D+j]; x+=W(s)*s; y+=W(v)*v;
            }
            a[j]=x%p; b[j]=y%p;
        }
        ft.inverse(a.data()); ft.inverse(b.data());
        U *ss=&S[t*D],*vv=&V[t*D],*ff=&F[t*D];
        for(int j=0;j<B && t*B+j<=N;++j) {
            int d=t*B+j;
            U x=add(a[j],ca[j],p),y=add(b[j],cb[j],p),s=0;
            if(d==l)s=seed;
            if(d>l) {
                I z=(6*I(y)-2*I(d)*x-(4*I(d)-6)*lastS)%I(p);
                if(z<0)z+=p;
                s=W(z)*inv[d]%p*inv[d-1-w]%p*inv[d-1+w]%p;
            }
            ss[j]=lastS=s; vv[j]=W(d)*s%p;
        }
        std::copy(a.begin()+B,a.end(),ca.begin());
        std::copy(b.begin()+B,b.end(),cb.begin());
        ft.forward(ss); ft.forward(vv);
        std::fill(aa.begin(),aa.end(),0);
        for(int h=1;h<=t;++h) {
            const U *x=&S[h*D],*y=&F[(t-h)*D];
            for(int j=0;j<D;++j)aa[j]+=W(x[j])*y[j];
        }
        for(int j=0;j<D;++j)a[j]=aa[j]%p;
        ft.inverse(a.data());
        for(int j=0;j<B && t*B+j<=N;++j) {
            int d=t*B+j;
            U x=add(a[j],cf[j],p);
            ff[j]=lastF=d?W(sub(lastF,x,p))*inv[d]%p:1;
            if(d)fac=W(fac)*d%p;
            if(d>=N-1)out[d-N+1]=W(fac)*fac%p*lastF%p;
        }
        std::copy(a.begin()+B,a.end(),cf.begin());
        ft.forward(ff);
    }
}
''')
subprocess.run(["c++","-std=c++17","-O3","-march=native","-shared","-fPIC",
                str(src),"-o",str(work/"block.so")], check=True)

driver = r'''
import ctypes, math, time, pickle
from decimal import Decimal, localcontext
from sympy import isprime
from pathlib import Path
work = Path(__file__).resolve().parent
fn = ctypes.CDLL(str(work/"block.so")).counts
fn.argtypes = [ctypes.c_int]*3+[ctypes.c_uint32,ctypes.POINTER(ctypes.c_uint32)]
fn.restype = None
def pair(N,w,B,p):
    assert B<=w+1 and (p-1)%(2*B)==0 and p>N+w
    assert (N//B+1)*(p-1)**2<2**64 and p<2**30
    out=(ctypes.c_uint32*2)()
    fn(N,w,B,p,out)
    return tuple(out)
def slow(N,w,p):
    s=[0]*(N+1); f=[1]; fac=1; ans=[]
    for d in range(1,N+1):
        fac=fac*d%p
        if d==w+1: s[d]=d*pow(fac,-2,p)%p
        elif d>w+1:
            s[d]=(sum((6*i*(d-i)-2*d)*s[i]*s[d-i] for i in range(w+1,d-w))
                  -(4*d-6)*s[d-1])*pow(d*((d-1)**2-w*w),-1,p)%p
        f.append((f[-1]-sum(s[i]*f[d-i] for i in range(w+1,d+1)))*pow(d,-1,p)%p)
        if d>=N-1: ans.append(fac*fac*f[-1]%p)
    return tuple(ans)
def run(m,seconds=245):
    N=m**6; rows=[N-1,N]; ks=[math.isqrt(4*n)+3*m for n in rows]
    W=list(range(ks[0]-2,ks[1]+2))
    B=1<<((min(W)+1).bit_length()-1)
    bound=math.factorial(N); clock=time.monotonic()
    path=work/("m%d.pkl"%m)
    state=pickle.loads(path.read_bytes()) if path.exists() else {}
    p0=(2**28-1)//(2*B)*(2*B)+1
    while (N//B+1)*(p0-1)**2>=2**64: p0-=2*B
    for w in W:
        M,X,p,num=state.get(w,(1,[0,0],p0,0))
        if M>bound: continue
        while M<=bound:
            while not isprime(p): p-=2*B
            r=pair(N,w,B,p); q=pow(M,-1,p)
            X=[x+M*(((v-x)*q)%p) for x,v in zip(X,r)]
            M*=p; num+=1; p-=2*B
            if num%64==0 and time.monotonic()-clock>seconds:
                state[w]=(M,X,p,num); path.write_bytes(pickle.dumps(state))
                print("partial width",w,"CRT bits",M.bit_length(),"of",bound.bit_length(),
                      "seconds",round(time.monotonic()-clock,2),flush=True)
                return
        while not isprime(p): p-=2*B
        assert tuple(x%p for x in X)==pair(N,w,B,p)
        assert all(0<=x<=math.factorial(n) for x,n in zip(X,rows))
        state[w]=(M,X,p,num); path.write_bytes(pickle.dumps(state))
        print("width",w,"primes",num,"floor(10^40 times cumulative probabilities)",
              [10**40*x//math.factorial(n) for x,n in zip(X,rows)],
              "seconds",round(time.monotonic()-clock,2),flush=True)
    for i,(n,k) in enumerate(zip(rows,ks)):
        A=[state[w][1][i] for w in range(k-2,k+2)]
        L,Z,H=[b-a for a,b in zip(A,A[1:])]
        assert min(L,Z,H)>0
        den=L*H; D=Z*Z-den
        with localcontext() as c:
            c.prec=40; scaled=m*m*(Decimal(Z*Z)/Decimal(den)).ln()
        print("n,k",n,k,"sign(D)",(D>0)-(D<0),"bits(abs(D))",abs(D).bit_length(),
              "D mod 10^18",D%10**18,"floor(10^20 R)",10**20*Z*Z//den,"m^2 C",scaled,flush=True)
'''
(work/"driver.py").write_text(driver)
scope={"__file__":str(work/"driver.py")}
exec(compile(driver,scope["__file__"],"exec"),scope)
for w,B in [(1,1),(7,8),(17,16),(39,32),(67,64)]:
    assert scope["pair"](220,w,B,65537)==scope["slow"](220,w,65537)
print("block recurrence agrees with scalar recurrence across block boundaries",flush=True)
scope["run"](5)
```
