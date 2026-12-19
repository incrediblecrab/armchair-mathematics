```python
from decimal import Decimal, getcontext
from fractions import Fraction
from hashlib import sha256
from math import factorial
from pathlib import Path
from subprocess import run, TimeoutExpired
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import isprime

start = monotonic()
m = 6
x = Fraction(m-1, m+1)
lo = 2*sum(x**i/i for i in range(1, 96, 2))
hi = lo + 2*x**97/(97*(1-x*x))
assert 16*7**3 <= 9*m**3*lo**2 < 9*m**3*hi**2 < 16*8**3
n, k = m**6, 2*m**3+7
fac = factorial(n)

# Fixed-index Toda coefficient solver from turns 3-4. Two independent
# prime lanes; no floating-point arithmetic in the coefficient solver.
src = r"""
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <iostream>
#include <thread>
#include <vector>
using namespace std;
using U=uint32_t; using L=uint64_t;
struct W{U a,b;};
struct Ring{
    U p; L recip; int T; vector<W>w,wi; W scale;
    U red(L x) const {
        U r=x-L((__uint128_t(x)*recip)>>64)*p;
        return min(r,r-p);
    }
    U mul(U a,U b)const{return red(L(a)*b);}
    U add(U a,U b)const{U c=a+b;return min(c,c-p);}
    U sub(U a,U b)const{U c=a+p-b;return min(c,c-p);}
    U pw(U a,U e)const{
        U v=1;for(;e;e>>=1){if(e&1)v=mul(v,a);a=mul(a,a);}return v;
    }
    W make(U a)const{return {a,U((L(a)<<32)/p)};}
    U tw(U x,W v)const{
        U q=(L(x)*v.b)>>32,r=x*v.a-q*p;
        return min(r,r-p);
    }
    Ring(U P,U root,int t):p(P),recip(~L(0)/P),T(t),w(t),wi(t){
        scale=make(p-(p-1)/T);
        root=pw(root,1024/T);
        if(pw(root,T/2)!=p-1)abort();
        for(int h=1;h<T;h*=2){
            U a=pw(root,T/(2*h)),b=pw(a,p-2),v=1,y=1;
            for(int i=0;i<h;i++){
                w[h+i]=make(v);wi[h+i]=make(y);
                v=mul(v,a);y=mul(y,b);
            }
        }
    }
    void fwd(U*x)const{
        for(int h=T/2;h;h/=2)for(int i=0;i<T;i+=2*h)for(int l=0;l<h;l++){
            U a=x[i+l],b=x[i+h+l];
            x[i+l]=add(a,b); x[i+h+l]=tw(sub(a,b),w[h+l]);
        }
    }
    void rev(U*x)const{
        for(int h=1;h<T;h*=2)for(int i=0;i<T;i+=2*h)for(int l=0;l<h;l++){
            U a=x[i+l],b=tw(x[i+h+l],wi[h+l]);
            x[i+l]=add(a,b);x[i+h+l]=sub(a,b);
        }
        for(int i=0;i<T;i++)x[i]=tw(x[i],scale);
    }
};
U coefficient(int n,int j,int B,U p,U root){
    int T=1;while(T<2*B)T*=2;
    int Q=n/B+1,h=j+1;
    if(B>h || T>1024 || p<=n+j || p>=(1u<<28) ||
       (__uint128_t(Q)*(p-1)*(p-1)>>64)!=0)abort();
    Ring nt(p,root,T);
    vector<U> inv(n+j+1);inv[1]=1;
    for(int i=2;i<=n+j;i++)inv[i]=p-nt.mul(p/i,inv[p%i]);
    U seed=1,olds=0,oldf=0;
    for(int i=1;i<=j;i++)seed=nt.mul(seed,inv[i]);
    seed=nt.mul(nt.mul(seed,seed),inv[h]);
    vector<U>s(Q*T),d(Q*T),f(Q*T),ox(B),oy(B),oz(B),x(T),y(T),z(T);
    vector<L>ax(T),ay(T),az(T);
    for(int q=0;q<Q;q++){
        fill(ax.begin(),ax.end(),0);fill(ay.begin(),ay.end(),0);
        for(int i=h/B;i<q-i;i++){
            int a=i*T,b=(q-i)*T;
            for(int l=0;l<T;l++){
                ax[l]+=L(s[a+l])*s[b+l];
                ay[l]+=L(d[a+l])*d[b+l];
            }
        }
        for(int l=0;l<T;l++){
            L X=2*ax[l],Y=2*ay[l];
            if(q/2>=h/B && q%2==0){
                int a=(q/2)*T+l;
                X+=L(s[a])*s[a];Y+=L(d[a])*d[a];
            }
            x[l]=nt.red(X);y[l]=nt.red(Y);
        }
        nt.rev(x.data());nt.rev(y.data());
        int len=min(B,n+1-q*B);
        for(int l=0;l<len;l++){
            int u=q*B+l;
            U X=nt.add(ox[l],x[l]),Y=nt.add(oy[l],y[l]);
            ox[l]=x[B+l];oy[l]=y[B+l];
            U v=0;
            if(u==h)v=seed;
            if(u>h){
                L num=(6-4LL*u)*olds+6LL*Y-2LL*u*X+6LL*u*p;
                v=nt.mul(nt.mul(nt.mul(nt.red(num),inv[u]),inv[u-1-j]),inv[u-1+j]);
            }
            olds=s[q*T+l]=v;d[q*T+l]=nt.mul(u,v);
        }
        nt.fwd(&s[q*T]);nt.fwd(&d[q*T]);
        fill(az.begin(),az.end(),0);
        for(int i=h/B;i<=q;i++){
            int a=i*T,b=(q-i)*T;
            for(int l=0;l<T;l++)az[l]+=L(s[a+l])*f[b+l];
        }
        for(int l=0;l<T;l++)z[l]=nt.red(az[l]);
        nt.rev(z.data());
        for(int l=0;l<len;l++){
            int u=q*B+l;
            U Z=nt.add(oz[l],z[l]);oz[l]=z[B+l];
            oldf=f[q*T+l]=u?nt.mul(nt.sub(oldf,Z),inv[u]):1;
        }
        if(q+1<Q)nt.fwd(&f[q*T]);
    }
    return oldf;
}
int main(){
    int n,j,B; cin>>n>>j>>B;
    vector<U>p,w;U a,b;
    while(cin>>a>>b){p.push_back(a);w.push_back(b);}
    vector<U>ans(p.size());
    atomic<int>pos(0);
    auto worker=[&](){for(;;){
        int i=pos++;if(i>=(int)p.size())break;
        ans[i]=coefficient(n,j,B,p[i],w[i]);
    }};
    thread t(worker);worker();t.join();
    for(U v:ans)cout<<v<<'\n';
}
"""

P, W, prod, p = [], [], 1, 2**28+1
while prod <= fac:
    p -= 1024
    assert p > n+k
    if not isprime(p):
        continue
    a = 2
    while pow(a, (p-1)//2, p) == 1:
        a += 1
    P.append(p)
    W.append(pow(a, (p-1)//1024, p))
    prod *= p

# Balanced CRT; scale each coefficient by (n!)^2 before reconstruction.
levels = [P]
while len(levels[-1]) > 1:
    v = levels[-1]
    levels.append([v[i]*(v[i+1] if i+1<len(v) else 1) for i in range(0,len(v),2)])
assert levels[-1] == [prod] and prod > fac
rr, ff = [prod], [fac]
for level in levels[-2::-1]:
    rr = [rr[i//2] % (p*p) for i,p in enumerate(level)]
    ff = [ff[i//2] % p for i,p in enumerate(level)]
weights = [pow(r//p,-1,p)*f*f % p for r,f,p in zip(rr,ff,P)]
def lift(residues):
    assert len(residues) == len(P)
    v = [r*w % p for r,w,p in zip(residues,weights,P)]
    for level in levels[:-1]:
        v = [v[i]*level[i+1]+v[i+1]*level[i] if i+1<len(v) else v[i]
             for i in range(0,len(v),2)]
    ans = v[0] % prod
    assert 0 < ans <= fac
    return ans

with TemporaryDirectory() as td:
    exe = str(Path(td)/"test")
    run(["c++","-x","c++","-","-O3","-march=native","-std=c++17","-pthread","-o",exe],
        input=src,text=True,check=True)
    def residues(nn,j,B,ps,ws,timeout=275):
        inp = f"{nn} {j} {B}\n"+"".join(f"{p} {w}\n" for p,w in zip(ps,ws))
        out = run([exe], input=inp, text=True, capture_output=True, check=True, timeout=timeout)
        return list(map(int,out.stdout.split()))
    # Check every candidate block size against the already certified m=5 CDF.
    known = 9936724316568306362227071484177094993901
    t0 = monotonic()
    head = 96
    best = None
    for B in (256, k-1):
        t = monotonic()
        r = residues(n,k-2,B,P[:head],W[:head])
        dt = monotonic()-t
        if best is not None:
            assert r == best[2]
        if best is None or dt < best[0]:
            best = dt,B,r
    # Cheap independent check using turn 1's exact P_{64,17}.
    z = 1433793329857354319299392958623006649104645615364624910127317753051031755925878351536809
    for b0 in (8,16):
        aa = residues(64,16,b0,P[:8],W[:8])
        bb = residues(64,17,b0,P[:8],W[:8])
        assert all((b-a)*factorial(64)**2%p == z%p for a,b,p in zip(aa,bb,P))
    dt,B,r = best
    estimate = dt*len(P)/head
    print("m,n,k =",m,n,k,"primes =",len(P),"B =",B,
          "projected seconds per cumulative count =",round(estimate,1),flush=True)
    cumul = []
    for j in range(k-2,k+2):
        remaining = 289-(monotonic()-start)
        if remaining < 4 or (cumul and remaining < 1.025*estimate):
            break
        t = monotonic()
        skip = head if j==k-2 else 0
        try:
            row = (r if skip else []) + residues(n,j,B,P[skip:],W[skip:],remaining-3)
        except TimeoutExpired:
            print("Time limit reached before completing j =",j,flush=True)
            break
        A = lift(row)
        cumul.append(A)
        estimate = monotonic()-t
        print("j =",j,"floor(10^50 cumulative count/n!) =",10**50*A//fac,
              "sha256 unsigned big endian =",sha256(A.to_bytes((A.bit_length()+7)//8,"big")).hexdigest(),
              "seconds =",round(estimate,1),flush=True)
    if len(cumul)==4:
        a,b,c = (y-x for x,y in zip(cumul,cumul[1:]))
        assert min(a,b,c)>0
        D=b*b-a*c
        getcontext().prec=50
        C=(Decimal(b*b)/Decimal(a*c)).ln()
        s=(3*Decimal(m).ln()/4)**(Decimal(2)/3)
        print("floor(10^24 D/(ac)) =",10**24*D//(a*c),
              "floor(10^24 D/(n!)^2) =",10**24*D//fac**2)
        print("C =",C,"scaled =",m*m*s.sqrt()*C,
              "D digest =",sha256(abs(D).to_bytes((abs(D).bit_length()+7)//8,"big")).hexdigest())
        if D<0:
            print("COUNTS (hex)",*(hex(v) for v in (a,b,c)),"D",hex(D))
```
