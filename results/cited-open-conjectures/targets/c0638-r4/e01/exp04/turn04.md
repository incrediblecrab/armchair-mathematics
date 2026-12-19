```python
from decimal import Decimal, getcontext
from fractions import Fraction
from hashlib import sha256
from math import factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import isprime

def offset(m):
    x = Fraction(m-1, m+1)
    lo = 2*sum(x**i/i for i in range(1, 96, 2))
    hi = lo + 2*x**97/(97*(1-x*x))
    d = 0
    while 16*(d+1)**3 <= 9*m**3*lo**2:
        d += 1
    assert 9*m**3*hi**2 < 16*(d+1)**3
    return d

# Same fixed-index coefficient recurrence as turn 3. Multiply blocks by
# exact NTT: sigma starts at j+1, so a block of length B <= j+1 can be
# solved before it contributes to sigma^2 or (z sigma')^2.
src = r"""
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t; using L=uint64_t;
struct Mod {
    U p; L recip;
    explicit Mod(U p):p(p),recip(~L(0)/p){}
    U red(L x) const {
        U r=U(x-L((__uint128_t(x)*recip)>>64)*p);
        return min(r,r-p);
    }
    U mul(U a,U b)const{return red(L(a)*b);}
    U add(U a,U b)const{U c=a+b;return min(c,c-p);}
    U sub(U a,U b)const{U c=a+p-b;return min(c,c-p);}
    U pw(U a,U b)const{
        U v=1;while(b){if(b&1)v=mul(a,v);a=mul(a,a);b>>=1;}return v;
    }
};
struct W {U a,pre;};
struct NTT:Mod {
    int T;
    vector<W> fw,iw;
    W scale;
    W make(U a)const{return {a,U((L(a)<<32)/p)};}
    U tw(U x,W w)const{
        U q=U((L(x)*w.pre)>>32);
        U r=x*w.a-q*p;
        return min(r,r-p);
    }
    NTT(U p,int T,U root):Mod(p),T(T),fw(T),iw(T){
        scale=make(p-(p-1)/T);
        for(int h=1;h<T;h*=2){
            U a=pw(root,T/(2*h)),b=pw(a,p-2),v=1,w=1;
            for(int i=0;i<h;i++){
                fw[h+i]=make(v);iw[h+i]=make(w);
                v=mul(v,a);w=mul(w,b);
            }
        }
    }
    void forward(U*x)const{
        for(int h=T/2;h;h/=2) for(int i=0;i<T;i+=2*h)
            for(int l=0;l<h;l++){
                U a=x[i+l],b=x[i+h+l];
                x[i+l]=add(a,b);x[i+h+l]=tw(sub(a,b),fw[h+l]);
            }
    }
    void inverse(U*x)const{
        for(int h=1;h<T;h*=2)for(int i=0;i<T;i+=2*h)
            for(int l=0;l<h;l++){
                U a=x[i+l],b=tw(x[i+h+l],iw[h+l]);
                x[i+l]=add(a,b);x[i+h+l]=sub(a,b);
            }
        for(int l=0;l<T;l++)x[l]=tw(x[l],scale);
    }
};
U coefficient(int n,int j,int B,const NTT &nt,const vector<U>&inv){
    int T=nt.T,Q=n/B+1,h=j+1;
    U p=nt.p,seed=1,olds=0,oldf=0;
    for(int i=1;i<=j;i++)seed=nt.mul(seed,inv[i]);
    seed=nt.mul(nt.mul(seed,seed),inv[h]);
    vector<U>s(Q*T),d(Q*T),f(Q*T),ox(B),oy(B),oz(B),x(T),y(T),z(T);
    vector<L>ax(T),ay(T),az(T);
    for(int q=0;q<Q;q++){
        fill(ax.begin(),ax.end(),0);fill(ay.begin(),ay.end(),0);
        for(int i=1;i<q-i;i++){
            int a=i*T,b=(q-i)*T;
            for(int l=0;l<T;l++){
                ax[l]+=L(s[a+l])*s[b+l];
                ay[l]+=L(d[a+l])*d[b+l];
            }
        }
        for(int l=0;l<T;l++){
            L X=2*ax[l],Y=2*ay[l];
            if(q>0 && q%2==0){
                int a=(q/2)*T+l;
                X+=L(s[a])*s[a];Y+=L(d[a])*d[a];
            }
            x[l]=nt.red(X);y[l]=nt.red(Y);
        }
        nt.inverse(x.data());nt.inverse(y.data());
        int len=min(B,n+1-q*B);
        for(int l=0;l<len;l++){
            int u=q*B+l;
            U X=nt.add(ox[l],x[l]),Y=nt.add(oy[l],y[l]);
            ox[l]=x[B+l];oy[l]=y[B+l];
            U v=0;
            if(u==h)v=seed;
            if(u>h){
                int64_t num=(6-4LL*u)*olds+6LL*Y-2LL*u*X+6LL*u*p;
                v=nt.mul(nt.mul(nt.mul(nt.red(num),inv[u]),inv[u-1-j]),inv[u-1+j]);
            }
            olds=s[q*T+l]=v;
            d[q*T+l]=nt.mul(u,v);
        }
        nt.forward(&s[q*T]);nt.forward(&d[q*T]);
        fill(az.begin(),az.end(),0);
        for(int i=1;i<=q;i++){
            int a=i*T,b=(q-i)*T;
            for(int l=0;l<T;l++)az[l]+=L(s[a+l])*f[b+l];
        }
        for(int l=0;l<T;l++)z[l]=nt.red(az[l]);
        nt.inverse(z.data());
        for(int l=0;l<len;l++){
            int u=q*B+l;
            U Z=nt.add(oz[l],z[l]);oz[l]=z[B+l];
            oldf=f[q*T+l]=u?nt.mul(nt.sub(oldf,Z),inv[u]):1;
        }
        if(q+1<Q)nt.forward(&f[q*T]);
    }
    return oldf;
}
int main(){
    int n,k,first,last; U p,w;
    while(cin>>n>>k>>first>>last>>p>>w){
        int B=min(256,k-1),T=1;while(T<2*B)T*=2;
        if(first<k-2 || last>k+1 || p>=1u<<27 || p<=n+k ||
           (__uint128_t(n/B+1)*(p-1)*(p-1)>>64)!=0)return 1;
        NTT nt(p,T,w);
        if(nt.pw(w,T/2)!=p-1)return 2;
        vector<U> inv(n+k+1);inv[1]=1;
        for(int i=2;i<=n+k;i++)inv[i]=p-nt.mul(p/i,inv[p%i]);
        for(int j=first;j<=last;j++)cout<<coefficient(n,j,B,nt,inv)<<' ';
        cout<<'\n';
    }
}
"""

getcontext().prec=55
started=monotonic()
with TemporaryDirectory() as td:
    exe=str(Path(td)/"edge")
    run(["c++","-x","c++","-","-O3","-march=native","-std=c++17","-o",exe],
        input=src,text=True,check=True)
    for m in (2,3,4,5):
        n=m**6; k=2*m**3+offset(m); B=min(256,k-1)
        T=1<<(2*B-1).bit_length()
        fact=factorial(n)
        mods=[];prod=1;p=2**27+1
        while prod<=fact:
            p-=T
            if not isprime(p): continue
            g=2
            while pow(g,(p-1)//2,p)==1: g+=1
            mods.append((p,pow(g,(p-1)//T,p)))
            prod*=p
        def residues(mods,lo,hi):
            text="".join(f"{n} {k} {lo} {hi} {p} {w}\n" for p,w in mods)
            rows=run([exe],input=text,text=True,capture_output=True,check=True).stdout.splitlines()
            assert len(rows)==len(mods)
            return [tuple(map(int,r.split())) for r in rows]
        lo,hi=k-2,k+1
        if m==5:
            start=monotonic()
            rows=residues(mods[:48],lo,hi)
            predicted=(monotonic()-start)*len(mods)/48
            avail=280-(monotonic()-started)
            print("m=5 projected full seconds",round(predicted,1),"remaining",round(avail,1),flush=True)
            take=min(4,int(4*avail/(1.15*predicted+2)))
            if take==0: break
            hi=lo+take-1
            rows=[r[:take] for r in rows]+residues(mods[48:],lo,hi)
        else:
            rows=residues(mods,lo,hi)
        A=[0]*(hi-lo+1);M=1
        for (p,w),r in zip(mods,rows):
            assert len(r)==len(A)
            iv,scale=pow(M,-1,p),pow(fact,2,p)
            for i,v in enumerate(r):
                A[i]+=M*((v*scale-A[i])*iv%p)
            M*=p
        assert M>fact and 0<A[0] and A[-1]<=fact and all(x<y for x,y in zip(A,A[1:]))
        print("m,n,k =",m,n,k,"primes =",len(mods),"j =",lo,"through",hi,
              "floor(10^40 cumulative counts/n!) =",[10**40*v//fact for v in A],flush=True)
        if len(A)==4:
            a,b,c=(y-x for x,y in zip(A,A[1:]))
            D=b*b-a*c
            gap=10**24*D//(a*c)
            if m<=4:
                assert gap=={2:243275056228017824669489,3:86264911974629581508179,
                             4:43394694597320545501849}[m]
            C=(Decimal(b*b)/Decimal(a*c)).ln()
            s=(3*Decimal(m).ln()/4)**(Decimal(2)/3)
            print("floor(10^24 D/(ac)) =",gap,"floor(10^24 D/(n!)^2) =",10**24*D//fact**2)
            print("C =",C,"scaled =",m*m*s.sqrt()*C,"D digest =",
                  sha256(abs(D).to_bytes((abs(D).bit_length()+7)//8,"big")).hexdigest(),flush=True)
            if D<0: print("COUNTS (hex)",*(hex(v) for v in (a,b,c)),"D",hex(D))
```
