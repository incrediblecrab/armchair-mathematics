```python
from math import comb, factorial
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from hashlib import sha256
from time import monotonic
import platform
from sympy import isprime

# Build, run every CRT batch, and certify all three rows in this one sandbox.
src = r'''
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
using namespace std;
using U=uint64_t;
#ifdef __AVX512F__
constexpr int W=8;
#elif defined(__AVX2__)
constexpr int W=4;
#else
constexpr int W=2;
#endif
constexpr int N=4096,H=N/2,K=166,TOP=1568+K;
constexpr int ns[]={10,1281,1282,1568};
struct V { double x[W]; };
V p,twop,ip,one;
inline V add(V a,V b){
    V r; for(int j=0;j<W;j++){double c=a.x[j]+b.x[j];r.x[j]=c>=twop.x[j]?c-twop.x[j]:c;}return r;
}
inline V subm(V a,V b){
    V r; for(int j=0;j<W;j++){double c=a.x[j]-b.x[j];r.x[j]=c<0?c+twop.x[j]:c;}return r;
}
// All representatives are integers in [0,2p). For p<2^48 the rounded
// quotient differs from the true quotient by <1; FMAs recover both residuals exactly.
inline V mul(V a,V b){
    V r; for(int j=0;j<W;j++){
        double c=a.x[j]*b.x[j], e=fma(a.x[j],b.x[j],-c);
        double q=nearbyint(c*ip.x[j]);
        r.x[j]=(fma(-q,p.x[j],c)+e)+p.x[j];
    }return r;
}
U mm(U a,U b,U m){return (__uint128_t)a*b%m;}
U pw(U a,U b,U m){U v=1;while(b){if(b&1)v=mm(v,a,m);a=mm(a,a,m);b>>=1;}return v;}
V rt[N],it[N],phasev[N],sc[13],idx[H],sqidx[H];
V a[N],b[N],c[N],g[H],x0[H],x1[H];
U primes[W],fac2[4][W],ans[W][4][K];
void fw(V* v,int n){
    for(int h=n/2;h;h/=2)for(int i=0;i<n;i+=2*h)for(int j=0;j<h;j++){
        V s=v[i+j],t=v[i+j+h];
        v[i+j]=add(s,t);v[i+j+h]=mul(subm(s,t),rt[h+j]);
    }
}
void bw(V* v,int n){
    for(int h=1;h<n;h*=2)for(int i=0;i<n;i+=2*h)for(int j=0;j<h;j++){
        V s=v[i+j],t=mul(v[i+j+h],it[h+j]);
        v[i+j]=add(s,t);v[i+j+h]=subm(s,t);
    }
    V f=sc[__builtin_ctz(n)];
    for(int i=0;i<n;i++)v[i]=mul(v[i],f);
}
void reciprocal(const V* f){
    g[0]=one;
    for(int t=1;t<H;t*=2){
        int m=2*t;
        copy_n(f,m,a);copy_n(g,t,b);fill(b+t,b+m,V{});
        fw(a,m);fw(b,m);for(int i=0;i<m;i++)a[i]=mul(a[i],b[i]);
        bw(a,m);copy_n(a+t,t,a);fill(a+t,a+m,V{});
        fw(a,m);for(int i=0;i<m;i++)a[i]=mul(a[i],b[i]);
        bw(a,m);for(int i=0;i<t;i++)g[t+i]=subm(V{},a[i]);
    }
}
int main(){
    if(!(cin>>primes[0])){cout<<W<<"\n";return 0;}
    for(int j=0;j<W;j++){
        if(j && !(cin>>primes[j]))return 2;
        U m=primes[j],r;cin>>r;
        if(m>=(1ULL<<48)||pw(r,N/2,m)!=m-1)return 3;
        p.x[j]=m;ip.x[j]=1./m;twop.x[j]=2*m;one.x[j]=1;
        U powers[N];powers[0]=1;
        for(int i=1;i<N;i++)powers[i]=mm(powers[i-1],r,m);
        for(int h=1;h<N;h*=2)for(int i=0;i<h;i++){
            int u=N/(2*h)*i;
            rt[h+i].x[j]=powers[u];it[h+i].x[j]=powers[(N-u)%N];
        }
        for(int i=0;i<N;i++){
            unsigned u=i,v=0;for(int z=0;z<12;z++){v=2*v+(u&1);u>>=1;}
            phasev[i].x[j]=powers[v];
        }
        for(int l=0;l<=12;l++)sc[l].x[j]=pw(1<<l,m-2,m);
        U f=1;
        for(int i=1;i<=TOP;i++){
            f=mm(f,i,m);
            for(int t=0;t<4;t++)if(i==ns[t])fac2[t][j]=mm(f,f,m);
        }
        U invf=pw(f,m-2,m);
        for(int i=TOP;i>=0;i--){x1[i].x[j]=mm(invf,invf,m);invf=mm(invf,i,m);}
        x0[0].x[j]=1;
        for(int i=0;i<H;i++){idx[i].x[j]=i+1;sqidx[i].x[j]=(i+1)*(i+1);}
    }
    V *prev=x0,*cur=x1;
    for(int k=1;k<=K;k++){
        for(int t=0;t<4;t++)for(int j=0;j<W;j++){
            U m=primes[j];
            U v=(U(cur[ns[t]].x[j])+2*m-U(prev[ns[t]].x[j]))%m;
            ans[j][t][k-1]=mm(v,fac2[t][j],m);
        }
        if(k==K)break;
        int top=TOP-k-1;
        reciprocal(prev);
        // D_{k-1}D_{k+1}=D_k(zD_k')'-z(D_k')^2.
        for(int i=0;i<=top;i++){
            a[i]=cur[i];b[i]=mul(sqidx[i],cur[i+1]);c[i]=mul(idx[i],cur[i+1]);
        }
        fill(a+top+1,a+N,V{});fill(b+top+1,b+N,V{});fill(c+top+1,c+N,V{});
        fw(a,N);fw(b,N);fw(c,N);
        for(int i=0;i<N;i++)a[i]=subm(mul(a[i],b[i]),mul(phasev[i],mul(c[i],c[i])));
        bw(a,N);
        fill(a+top+1,a+N,V{});copy_n(g,top+1,b);fill(b+top+1,b+N,V{});
        fw(a,N);fw(b,N);for(int i=0;i<N;i++)a[i]=mul(a[i],b[i]);
        bw(a,N);copy_n(a,top+1,prev);swap(cur,prev);
    }
    for(int j=0;j<W;j++){
        cout<<primes[j];for(auto &row:ans[j])for(auto v:row)cout<<' '<<v;
        cout<<'\n';
    }
}
'''
ns = (10,1281,1282,1568)
K = 166
start = monotonic()
with TemporaryDirectory(prefix="lis-cert-") as temp:
    w = Path(temp)
    (w/"t.cpp").write_text(src)
    flags = ["g++","-std=c++17","-O3","-march=native","-fno-math-errno",
             "-fno-trapping-math","-ffp-contract=off"]
    if platform.machine()=="x86_64":
        flags.append("-mprefer-vector-width=512")
    exe = str(w/"t")
    run(flags+[str(w/"t.cpp"),"-o",exe],check=True)
    W = int(run([exe],input=b"",capture_output=True,check=True).stdout)
    X = [0]*(4*K)
    M, v, count = 1, 2**47+1, 0
    target = factorial(1568)
    cats = [comb(2*n,n)//(n+1)-1 for n in ns]
    small = [1,16795,569794,1604098,1100902,296326,38281,2521,81,1]+[0]*(K-10)
    while M <= target:
        block = []
        while len(block)<W:
            if isprime(v):
                base = 2
                while True:
                    r = pow(base,(v-1)//4096,v)
                    if pow(r,2048,v)==v-1:
                        break
                    base += 1
                block.append((v,r))
            v += 4096
        data = "".join(f"{p} {r}\n" for p,r in block).encode()
        lines = run([exe],input=data,capture_output=True,check=True).stdout.splitlines()
        assert len(lines)==W
        for line,(p,r) in zip(lines,block):
            m,*row = map(int,line.split())
            assert m==p and len(row)==len(X) and all(0<=a<p for a in row)
            assert row[:K]==small
            for t,cat in enumerate(cats):
                assert row[t*K:t*K+2]==[1,cat%p]
            inv = pow(M,-1,p)
            X = [x+M*((inv*(a-x))%p) for x,a in zip(X,row)]
            M *= p
            count += 1
    print("CRT primes",count,"product bits",M.bit_length(),"1568! bits",target.bit_length(),
          "elapsed",round(monotonic()-start,2),flush=True)

S,D = 1<<256,10**15
def up(a,b):
    return -(-a//b)

for t,n in enumerate(ns[1:],1):
    exact = [0]+X[t*K:(t+1)*K]
    nf = factorial(n)
    assert all(0<a<=nf for a in exact[1:]) and sum(exact)<nf
    digest = sha256(("\n".join(format(x,"x") for x in exact[1:])+"\n").encode()).hexdigest()
    B = [nf]
    for s in range(n):
        B.append(B[-1]*(n-s)//(s+1)**2)
    # E[b] bounds the count with lambda_1+lambda_2 >= b: split a tableau
    # at its top two rows, and bound their dimension-square sum by 4^h.
    E = [0]*(n+2)
    for h in range(n,-1,-1):
        E[h] = E[h+1]+(B[h]<<(2*h))
    lo = exact+[0]*(n+1-K)
    hi = lo.copy()
    first = 164 if n==1568 else 151
    for k in range(first,n+1):
        term = A = B[k]
        for s in range(k,n):
            h = s-k
            term = term*((2*s+1)*(2*s)*(n-s))//((h+1)*(2*s-h)*(s+1)**2)
            A += term if h%2 else -term
        err = E[min(n+1,2*k+2)]
        if k<=K:
            assert A-err<=exact[k]<=A
        else:
            assert 0<A-err<=A
            lo[k],hi[k] = A-err,A
    assert len(lo)==n+2 and lo[0]==hi[0]==lo[-1]==hi[-1]==0
    assert sum(lo)<=nf<=sum(hi)
    print("n",n,"prefix SHA256",digest,"cross-checked k",(first,K),flush=True)
    l,u = [0]*(n+2),[0]*(n+2)
    for k in range(1,n+1):
        l[k] = S*lo[k-1]*lo[k+1]//hi[k]**2
        u[k] = up(S*hi[k-1]*hi[k+1],lo[k]**2)
    for j in range(20):
        assert all(0<=a<=b for a,b in zip(l,u))
        k = max(range(1,n+1),key=l.__getitem__)
        m = max(u)
        assert m<S,("positivity unresolved",n,j,u.index(m))
        contenders = [i for i in range(1,n+1) if u[i]>=l[k]]
        above = (sum(8*a>3*S for a in l),sum(8*b>3*S for b in u))
        print("depth",j,"possible maximizers",contenders,"10^15*whole max in",
              (D*l[k]//S,up(D*m,S)),"sites above 3/8",above,flush=True)
        if 8*m<=3*S:
            break
        nl,nu = [0]*(n+2),[0]*(n+2)
        for k in range(2,n):
            nl[k] = l[k]**2*(S-u[k-1])*(S-u[k+1])//(S*(S-l[k])**2)
            nu[k] = up(u[k]**2*(S-l[k-1])*(S-l[k+1]),S*(S-u[k])**2)
        l,u = nl,nu
    else:
        print("barrier unresolved",n,flush=True)
```
