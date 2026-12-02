```python
from math import comb, factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import isprime

# Integer-only NTT. Each lane uses Montgomery radix 2^32 and p < 2^30.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
using namespace std;
using u=uint32_t; using d=uint64_t;
constexpr int W=8,N=4096,H=2048,K=166,T=1568+K;
constexpr int ns[]={10,1281,1282,1568};
struct V {u x[W];};
V p,p2,negInv,one,scale[13],root[N],iroot[N],phase[N],idx[H],sq[H];
V a[N],b[N],c[N],g[H],x[H],y[H];
u ans[W][4][K],factor[W][4];
inline V add(V a,V b){
    V z;for(int j=0;j<W;j++){u t=a.x[j]+b.x[j];z.x[j]=t>=p2.x[j]?t-p2.x[j]:t;}return z;
}
inline V sub(V a,V b){
    V z;for(int j=0;j<W;j++){u t=a.x[j]+p2.x[j]-b.x[j];z.x[j]=t>=p2.x[j]?t-p2.x[j]:t;}return z;
}
inline V mul(V a,V b){
    V z;for(int j=0;j<W;j++){
        d t=d(a.x[j])*b.x[j];u s=u(t)*negInv.x[j];
        z.x[j]=u((t+d(s)*p.x[j])>>32);
    }return z;
}
u power(u a,u e,u m){d v=1;while(e){if(e&1)v=v*a%m;a=d(a)*a%m;e>>=1;}return v;}
void fw(V* f,int n){
    for(int h=n/2;h;h/=2)for(int i=0;i<n;i+=2*h)for(int j=0;j<h;j++){
        V s=f[i+j],t=f[i+j+h];f[i+j]=add(s,t);f[i+j+h]=mul(sub(s,t),root[h+j]);
    }
}
void bw(V* f,int n){
    for(int h=1;h<n;h*=2)for(int i=0;i<n;i+=2*h)for(int j=0;j<h;j++){
        V s=f[i+j],t=mul(f[i+j+h],iroot[h+j]);f[i+j]=add(s,t);f[i+j+h]=sub(s,t);
    }
    V v=scale[__builtin_ctz(n)];for(int i=0;i<n;i++)f[i]=mul(f[i],v);
}
void reciprocal(const V* f){
    g[0]=one;
    for(int t=1;t<H;t*=2){
        int n=2*t;
        copy_n(f,n,a);copy_n(g,t,b);fill(b+t,b+n,V{});
        fw(a,n);fw(b,n);for(int i=0;i<n;i++)a[i]=mul(a[i],b[i]);
        bw(a,n);copy_n(a+t,t,a);fill(a+t,a+n,V{});
        fw(a,n);for(int i=0;i<n;i++)a[i]=mul(a[i],b[i]);
        bw(a,n);for(int i=0;i<t;i++)g[t+i]=sub(V{},a[i]);
    }
}
int main(){
    for(int j=0;j<W;j++){
        u m,r;if(!(cin>>m>>r)||m>=(1u<<30)||power(r,2048,m)!=m-1)return 2;
        u inv=1;for(int i=0;i<5;i++)inv*=2-m*inv;
        p.x[j]=m;p2.x[j]=2*m;negInv.x[j]=0u-inv;
        const u R=(d(1)<<32)%m;
        auto enc=[&](u v){return u(d(v)*R%m);};
        one.x[j]=R;
        u pw[N];pw[0]=R;for(int i=1;i<N;i++)pw[i]=d(pw[i-1])*r%m;
        for(int h=1;h<N;h*=2)for(int i=0;i<h;i++){
            int q=N/(2*h)*i;
            root[h+i].x[j]=pw[q];iroot[h+i].x[j]=pw[(N-q)%N];
        }
        for(int i=0;i<N;i++){
            int q=i,v=0;for(int z=0;z<12;z++){v=2*v+(q&1);q>>=1;}phase[i].x[j]=pw[v];
        }
        for(int z=0;z<13;z++)scale[z].x[j]=enc(power(1<<z,m-2,m));
        u f=1,ri=power(R,m-2,m);
        for(int i=1;i<=T;i++){
            f=d(f)*i%m;
            for(int t=0;t<4;t++)if(i==ns[t])factor[j][t]=d(f)*f%m*ri%m;
        }
        u z=power(f,m-2,m);
        for(int i=T;i>=0;i--){y[i].x[j]=enc(d(z)*z%m);z=d(z)*i%m;}
        x[0].x[j]=R;
        for(int i=0;i<H;i++){idx[i].x[j]=enc(i+1);sq[i].x[j]=enc((i+1)*(i+1));}
    }
    V *prev=x,*cur=y;
    for(int k=1;k<=K;k++){
        for(int t=0;t<4;t++){
            V delta=sub(cur[ns[t]],prev[ns[t]]);
            for(int j=0;j<W;j++)ans[j][t][k-1]=d(delta.x[j])*factor[j][t]%p.x[j];
        }
        if(k==K)break;
        int top=T-k-1;
        reciprocal(prev);
        for(int i=0;i<=top;i++){
            a[i]=cur[i];b[i]=mul(sq[i],cur[i+1]);c[i]=mul(idx[i],cur[i+1]);
        }
        fill(a+top+1,a+N,V{});fill(b+top+1,b+N,V{});fill(c+top+1,c+N,V{});
        fw(a,N);fw(b,N);fw(c,N);
        for(int i=0;i<N;i++)a[i]=sub(mul(a[i],b[i]),mul(phase[i],mul(c[i],c[i])));
        bw(a,N);fill(a+top+1,a+N,V{});
        copy_n(g,top+1,b);fill(b+top+1,b+N,V{});fw(a,N);fw(b,N);
        for(int i=0;i<N;i++)a[i]=mul(a[i],b[i]);
        bw(a,N);copy_n(a,top+1,prev);swap(cur,prev);
    }
    for(int j=0;j<W;j++){
        cout<<p.x[j];for(auto &row:ans[j])for(auto e:row)cout<<' '<<e;cout<<'\n';
    }
}
'''
start = monotonic()
ns = (10,1281,1282,1568)
K, W = 166,8
cats = [comb(2*n,n)//(n+1)-1 for n in ns]
target = factorial(1568)
pr, prod = [],1
for p in range(2**29+1,2**30,4096):
    if isprime(p):
        r = next(r for h in range(2,10000)
                 if pow(r:=pow(h,(p-1)//4096,p),2048,p)==p-1)
        pr.append((p,r))
        prod *= p
        if prod>target and len(pr)%W==0:
            break
assert prod>target and len(pr)%W==0
print("integer CRT schedule:",len(pr),"primes,",prod.bit_length(),"bits",flush=True)
X, M = [0]*(4*K),1
with TemporaryDirectory() as tmp:
    src,exe = Path(tmp)/"t.cpp",Path(tmp)/"t"
    src.write_text(cpp)
    run(["g++","-std=c++17","-O3","-march=native",str(src),"-o",str(exe)],check=True)
    for i in range(0,len(pr),W):
        batch = pr[i:i+W]
        data = "".join(f"{p} {r}\n" for p,r in batch).encode()
        lines = run([str(exe)],input=data,capture_output=True,check=True,timeout=60).stdout.splitlines()
        assert len(lines)==W
        for line,(p,r) in zip(lines,batch):
            m,*v = map(int,line.split())
            assert m==p and len(v)==len(X) and all(0<=a<p for a in v)
            assert v[:K]==[1,16795,569794,1604098,1100902,296326,38281,2521,81,1]+[0]*(K-10)
            assert all(v[t*K:t*K+2]==[1,cats[t]%p] for t in range(4))
            inv = pow(M,-1,p)
            X = [x+M*(((a-x)*inv)%p) for a,x in zip(v,X)]
            M *= p
        if i%64==0 or i+W==len(pr):
            print("reconstructed mod",i+W,"primes, seconds",round(monotonic()-start,2),flush=True)
assert M==prod

S,D = 2**256,10**15
def ceildiv(a,b): return -(-a//b)
for t,n in enumerate(ns[1:],1):
    f = factorial(n)
    lo = [0]+X[t*K:(t+1)*K]+[0]*(n+1-K)
    hi = lo.copy()
    assert all(0<a<=f for a in lo[1:K+1])
    B = [f]
    for s in range(n):
        B.append(B[-1]*(n-s)//(s+1)**2)
    E = [0]*(n+2)
    for s in range(n,-1,-1):
        E[s]=E[s+1]+(B[s]<<(2*s))
    first = 164 if n==1568 else 151
    for k in range(first,n+1):
        A = term = B[k]
        for s in range(k,n):
            h=s-k
            term=term*((2*s+1)*(2*s)*(n-s))//((h+1)*(2*s-h)*(s+1)**2)
            A += term if h%2 else -term
        err=E[min(2*k+2,n+1)]
        if k<=K:
            assert A-err<=lo[k]<=A
        else:
            assert A>err
            lo[k],hi[k]=A-err,A
    assert sum(lo)<=f<=sum(hi)
    l,u = [0]*(n+2),[0]*(n+2)
    for k in range(1,n+1):
        l[k]=S*lo[k-1]*lo[k+1]//hi[k]**2
        u[k]=ceildiv(S*hi[k-1]*hi[k+1],lo[k]**2)
    print("n",n,"depth, unique maximizer, floor(10^15 max q), number above 3/8:",flush=True)
    for j in range(20):
        assert all(0<=a<=b<S for a,b in zip(l,u)),("unresolved positivity",n,j)
        k=max(range(1,n+1),key=l.__getitem__)
        assert all(u[i]<l[k] for i in range(1,n+1) if i!=k)
        assert D*l[k]//S==D*u[k]//S
        cnt=sum(8*a>3*S for a in l)
        assert cnt==sum(8*b>3*S for b in u)
        print(j,k,D*l[k]//S,cnt,flush=True)
        if not cnt: break
        nl,nu=[0]*(n+2),[0]*(n+2)
        for k in range(2,n):
            nl[k]=l[k]**2*(S-u[k-1])*(S-u[k+1])//(S*(S-l[k])**2)
            nu[k]=ceildiv(u[k]**2*(S-l[k-1])*(S-l[k+1]),S*(S-u[k])**2)
        l,u=nl,nu
    else:
        print("barrier not reached",flush=True)
```
