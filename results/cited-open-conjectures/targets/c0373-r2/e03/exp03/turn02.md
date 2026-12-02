```python
import os, tempfile, subprocess, pathlib, sys, time

work = pathlib.Path(tempfile.mkdtemp(prefix="gessel4128-"))
print("Private work directory:", work, flush=True)
src = r'''
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using U=uint32_t;
using W=uint64_t;
using V=std::vector<U>;
struct Engine {
    U p, two, pinv, one;
    int M;
    V root[2], shoup[2], scale;
    Engine(U prime,int maxlen):p(prime),two(2*p),M(maxlen),scale(M+1) {
        pinv=1;
        for(int i=0;i<5;i++) pinv*=2-p*pinv;
        one=(W(1)<<32)%p;
        U w=0;
        for(U g=2;;g++) {
            w=power(g,(p-1)/M);
            if(power(w,M/2)!=1) break;
        }
        for(int s=0;s<2;s++) {
            root[s].resize(M); shoup[s].resize(M);
            for(int h=1;h<M;h*=2) {
                U step=power(w,M/(2*h)), z=1;
                for(int j=0;j<h;j++) {
                    root[s][h+j]=z;
                    shoup[s][h+j]=(W(z)<<32)/p;
                    z=W(z)*step%p;
                }
            }
            w=power(w,p-2);
        }
        for(int l=1;l<=M;l*=2) scale[l]=W(power(l,p-2))*one%p;
    }
    U power(U x,U e) const {
        U y=1;
        while(e) {if(e&1)y=W(y)*x%p; x=W(x)*x%p; e>>=1;}
        return y;
    }
    U fold(U x) const {return std::min(x,x-two);}
    U add(U x,U y) const {return fold(x+y);}
    U sub(U x,U y) const {return fold(x+two-y);}
    U mont(U x,U y) const {
        W t=W(x)*y;
        return U(t>>32)+p-U((W(U(t)*pinv)*p)>>32);
    }
    U tw(U x,U w,U q) const {return x*w-U((W(x)*q)>>32)*p;}
    void fwd(V &a) const {
        int n=a.size();
        for(int h=n/2;h>=1;h/=2) {
            for(int i=0;i<n;i+=2*h) {
                U *lo=&a[i], *hi=&a[i+h];
                for(int j=0;j<h;j++) {
                    U x=lo[j],y=hi[j];
                    lo[j]=add(x,y);
                    hi[j]=tw(sub(x,y),root[0][h+j],shoup[0][h+j]);
                }
            }
        }
    }
    void back(V &a) const {
        int n=a.size();
        for(int h=1;h<n;h*=2) {
            for(int i=0;i<n;i+=2*h) {
                U *lo=&a[i], *hi=&a[i+h];
                for(int j=0;j<h;j++) {
                    U x=lo[j],y=tw(hi[j],root[1][h+j],shoup[1][h+j]);
                    lo[j]=add(x,y); hi[j]=sub(x,y);
                }
            }
        }
        for(U &v:a) v=mont(v,scale[n]);
    }
    V inverse(const V &a) const {
        V b(1,one);
        for(int h=1;h<(int)a.size();h*=2) {
            V x(2*h),y=b; y.resize(2*h);
            std::copy_n(a.begin(),std::min<int>(2*h,a.size()),x.begin());
            fwd(x); fwd(y);
            for(int i=0;i<2*h;i++) x[i]=mont(x[i],y[i]);
            back(x);
            std::fill_n(x.begin(),h,0);
            fwd(x);
            for(int i=0;i<2*h;i++) x[i]=mont(x[i],y[i]);
            back(x);
            b.resize(2*h);
            for(int i=h;i<2*h;i++) b[i]=sub(0,x[i]);
        }
        b.resize(a.size());
        return b;
    }
    V counts(int n,int lo,int K) const {
        int t=n+K+1;
        V a(t),b(t),ix(t),res;
        a[0]=one;
        U fac=1,nfac=0;
        for(int i=0;i<t;i++) {
            if(i) fac=W(fac)*i%p;
            if(i==n)nfac=W(fac)*fac%p;
            ix[i]=W(one)*i%p;
        }
        U z=power(fac,p-2);
        for(int i=t-1;i>=0;i--) {
            b[i]=W(W(z)*z%p)*one%p;
            z=W(z)*i%p;
        }
        for(int k=1;k<=K;k++) {
            if(k>=lo) res.push_back(mont(sub(b[n],a[n]),nfac)%p);
            if(k==K)break;
            // z D_{k-1} D_{k+1} = D_k theta^2 D_k - (theta D_k)^2.
            V x(M),y(M),v(M);
            for(int i=0;i<t;i++) {
                x[i]=b[i]; y[i]=mont(b[i],ix[i]); v[i]=mont(y[i],ix[i]);
            }
            fwd(x); fwd(y); fwd(v);
            for(int i=0;i<M;i++) x[i]=sub(mont(x[i],v[i]),mont(y[i],y[i]));
            back(x);
            for(int i=0;i<t;i++) x[i]=x[i+1];
            std::fill(x.begin()+t,x.end(),0);
            V ai=inverse(a); ai.resize(M);
            fwd(ai); fwd(x);
            for(int i=0;i<M;i++) x[i]=mont(x[i],ai[i]);
            back(x); x.resize(t);
            a.swap(b); b.swap(x);
        }
        return res;
    }
};
int main(int argc,char **argv) {
    if(argc!=5)return 2;
    U p=std::strtoul(argv[1],nullptr,10);
    int n=std::atoi(argv[2]),lo=std::atoi(argv[3]),k=std::atoi(argv[4]);
    int m=std::bit_ceil(unsigned(2*(n+k+1)));
    if(p>=(1u<<30)||(p-1)%m)return 3;
    Engine E(p,m);
    auto v=E.counts(n,lo,k);
    std::printf("%u",p);
    for(auto x:v) std::printf(" %u",x);
    std::puts("");
}
'''
(work/"g.cpp").write_text(src)
subprocess.run(["g++","-std=c++20","-O3","-march=native",str(work/"g.cpp"),
                "-o",str(work/"g")],check=True)
driver = r'''
import concurrent.futures, math, os, pathlib, subprocess, sys, time
from sympy import isprime
w=pathlib.Path(__file__).resolve().parent
def calc(p,n=4128,lo=121,k=138):
    return subprocess.check_output([str(w/"g"),str(p),str(n),str(lo),str(k)],text=True).strip()
pr=[]
product=1
bound=math.factorial(4128)
for u in range((2**30-2)//16384,0,-1):
    p=16384*u+1
    if isprime(p):
        pr.append(p); product*=p
        if product>bound:break
assert product>bound
assert list(map(int,calc(pr[0],10,1,10).split()[1:]))==[1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
f=w/"residues"
done=set()
if f.exists():
    for line in f.read_text().splitlines():
        a=list(map(int,line.split()))
        assert len(a)==19
        done.add(a[0])
todo=iter(p for p in pr if p not in done)
start=time.monotonic()
limit=float(sys.argv[1])
workers=int(sys.argv[2])
print("CRT primes needed:",len(pr),"previously completed:",len(done),flush=True)
with concurrent.futures.ThreadPoolExecutor(workers) as pool, f.open("a",buffering=1) as out:
    jobs={}
    def submit():
        p=next(todo,None)
        if p is not None: jobs[pool.submit(calc,p)]=p
    for _ in range(workers):submit()
    first=True
    while jobs:
        ready,_=concurrent.futures.wait(jobs,return_when=concurrent.futures.FIRST_COMPLETED)
        for job in ready:
            p=jobs.pop(job)
            line=job.result()
            a=list(map(int,line.split()))
            assert len(a)==19 and a[0]==p and all(0<=x<p for x in a[1:])
            out.write(line+"\n")
            done.add(p)
            if first:
                print("first new residue:",line,"elapsed:",round(time.monotonic()-start,3),flush=True)
                first=False
            if time.monotonic()-start<limit:submit()
print("saved:",len(done),"/",len(pr),"elapsed:",round(time.monotonic()-start,2),flush=True)
if len(done)==len(pr):
    X=[0]*18; Q=1
    for line in f.read_text().splitlines():
        p,*a=map(int,line.split())
        inv=pow(Q,-1,p)
        X=[x+Q*((y-x)*inv%p) for x,y in zip(X,a)]
        Q*=p
    assert Q>bound and all(0<x<bound for x in X) and sum(X)<bound
    import hashlib
    print("input SHA256 (unsigned big endian, each padded to 5455 bytes):",
          hashlib.sha256(b"".join(x.to_bytes(5455,"big") for x in X)).hexdigest())
    a=X; left=121
    for d in range(1,9):
        b=[a[i]*a[i]-a[i-1]*a[i+1] for i in range(1,len(a)-1)]
        print("depth",d,"stencil nonpositive", [left+1+i for i,x in enumerate(b) if x<=0],
              "floor(10^12 * new/old^2) at 129,130",
              [10**12*b[k-left-1]//(a[k-left]**2) for k in (129,130)],flush=True)
        a=b;left+=1
'''
(work/"run.py").write_text(driver)
print("affinity",len(os.sched_getaffinity(0)),flush=True)
subprocess.run([sys.executable,str(work/"run.py"),"245","3"],check=True)
```
