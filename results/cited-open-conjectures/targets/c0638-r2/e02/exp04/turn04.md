```python
import ctypes
import os
import subprocess
import tempfile
from decimal import Decimal, localcontext
from math import comb, factorial
from time import monotonic
from sympy import isprime

src = r'''
#include <algorithm>
#include <cstdint>
#include <map>
#include <vector>
using u=uint32_t; using w=uint64_t;
using V=std::vector<u>; using W=std::vector<w>;
static u pw(u a,u e,u p){
    u v=1;
    while(e){if(e&1)v=w(v)*a%p;a=w(a)*a%p;e>>=1;}return v;
}
struct NTT{
    int L;u p,invL;V rev,rt[2],qt[2];
    NTT(int len,u mod):L(len),p(mod),invL(pw(len,p-2,p)),rev(len){
        u root;
        for(u g=2;;++g){root=pw(g,(p-1)/L,p);if(pw(root,L/2,p)!=1)break;}
        for(int i=1;i<L;++i)rev[i]=(rev[i/2]>>1)|((i&1)*(L/2));
        for(int d=0;d<2;++d){
            rt[d].resize(L);qt[d].resize(L);
            for(int s=1;s<L;s*=2){
                u a=1,b=pw(root,L/(2*s),p);
                for(int r=0;r<s;++r){
                    rt[d][s+r]=a;qt[d][s+r]=(w(a)<<32)/p;a=w(a)*b%p;
                }
            }
            root=pw(root,p-2,p);
        }
    }
    void apply(V &v,int d)const{
        for(int i=0;i<L;++i)if(i<int(rev[i]))std::swap(v[i],v[rev[i]]);
        for(int s=1;s<L;s*=2)for(int a=0;a<L;a+=2*s)for(int r=0;r<s;++r){
            u x=v[a+r],y=v[a+s+r],hi=w(y)*qt[d][s+r]>>32;
            u z=y*rt[d][s+r]-hi*p;if(z>=p)z-=p;
            u sum=x+z,dif=x+p-z;
            v[a+r]=sum>=p?sum-p:sum;v[a+s+r]=dif>=p?dif-p:dif;
        }
        if(d)for(auto &x:v)x=w(x)*invL%p;
    }
    void unpack(const W &acc,V &carry,V &out)const{
        V tmp(L);int B=L/2;
        for(int i=0;i<L;++i)tmp[i]=acc[i]%p;
        apply(tmp,1);
        for(int i=0;i<B;++i){
            u x=tmp[i]+carry[i];out[i]=x>=p?x-p:x;carry[i]=tmp[B+i];
        }
    }
};
static u coeff(int n,int j,int B,const NTT &nt,const V &inv){
    int L=2*B,T=n/B;u p=nt.p,seed=1;
    for(int q=1;q<=j+1;++q)seed=w(seed)*inv[q]%p;
    seed=w(seed)*seed%p*(j+1)%p;
    std::vector<V> H(T+1,V(L)),D(T+1,V(L)),F(T+1,V(L));
    V cH(B),cD(B),cF(B),sH(B),sD(B),sF(B);
    u lastH=0,lastF=0;
    for(int t=0;t<=T;++t){
        W ah(L),ad(L),af(L);
        for(int b=1;2*b<t;++b)for(int i=0;i<L;++i){
            ah[i]+=2*w(H[b][i])*H[t-b][i];
            ad[i]+=2*w(D[b][i])*D[t-b][i];
        }
        if(t && !(t&1))for(int i=0;i<L;++i){
            ah[i]+=w(H[t/2][i])*H[t/2][i];ad[i]+=w(D[t/2][i])*D[t/2][i];
        }
        nt.unpack(ah,cH,sH);nt.unpack(ad,cD,sD);
        for(int i=0;i<B && t*B+i<=n;++i){
            int q=t*B+i;u x=0;
            if(q==j+1)x=seed;
            if(q>j+1){
                u pos=6*w(sD[i])%p,neg=(2*w(q)*sH[i]+(4*w(q)-6)*lastH)%p;
                u div=w(inv[q])*inv[q-1-j]%p*inv[q-1+j]%p;
                x=w(pos+p-neg)*div%p;
            }
            H[t][i]=lastH=x;D[t][i]=w(q)*x%p;
        }
        nt.apply(H[t],0);nt.apply(D[t],0);
        for(int b=1;b<=t;++b)for(int i=0;i<L;++i)af[i]+=w(H[b][i])*F[t-b][i];
        nt.unpack(af,cF,sF);
        for(int i=0;i<B && t*B+i<=n;++i){
            int q=t*B+i;F[t][i]=lastF=q?w(lastF+p-sF[i])*inv[q]%p:1;
        }
        if(t!=T)nt.apply(F[t],0);
    }
    return lastF;
}
extern "C" void masses(int n,int k,int B,u p,u* out){
    NTT nt(2*B,p);V inv(n+k+3);inv[1]=1;u fac=1;
    for(int q=2;q<int(inv.size());++q) inv[q]=p-w(p/q)*inv[p%q]%p;
    for(int q=2;q<=n;++q)fac=w(fac)*q%p;
    u scale=w(fac)*fac%p,prev=coeff(n,k-2,B,nt,inv);
    for(int i=0;i<3;++i){
        u cur=coeff(n,k-1+i,B,nt,inv);
        out[i]=w(cur+p-prev)*scale%p;prev=cur;
    }
}

// Independent check: original neighboring-index radial Toda, not the scalar ODE.
constexpr u P=998244353;
static V mul(const V &a,const V &b,int keep){
    int na=std::min<int>(keep,a.size()),nb=std::min<int>(keep,b.size());
    int size=std::min(keep,na+nb-1);
    if(std::min(na,nb)<=8){
        V out(size);
        for(int i=0;i<na;++i)for(int j=0;j<nb && i+j<size;++j)
            out[i+j]=(out[i+j]+w(a[i])*b[j])%P;
        return out;
    }
    int L=1;while(L<na+nb-1)L*=2;
    static std::map<int,NTT> transforms;
    auto &nt=transforms.try_emplace(L,L,P).first->second;
    V x(L),y(L);std::copy_n(a.begin(),na,x.begin());std::copy_n(b.begin(),nb,y.begin());
    nt.apply(x,0);nt.apply(y,0);
    for(int i=0;i<L;++i)x[i]=w(x[i])*y[i]%P;
    nt.apply(x,1);x.resize(size);return x;
}
static V reciprocal(const V &a,int keep){
    if(a.size()==1)return V(1,1);
    V v(1,1);
    while(int(v.size())<keep){
        int h=v.size(),end=std::min(keep,h*2);
        V prod=mul(a,v,end),e(prod.begin()+h,prod.end());
        V corr=mul(v,e,end-h);
        for(u x:corr)v.push_back(x?P-x:0);
    }
    return v;
}
extern "C" void toda(int n,int k,u* out){
    int d=n+k;V prev(1,1),cur(d+1),inv(d+1);
    inv[1]=1;u f=1,fac=1;cur[0]=1;
    for(int i=1;i<=d;++i){
        if(i>1)inv[i]=P-w(P/i)*inv[P%i]%P;
        f=w(f)*inv[i]%P;cur[i]=w(f)*f%P;
        if(i<=n)fac=w(fac)*i%P;
    }
    for(int j=1;j<=k;++j){
        int h=cur.size()-1;V a(h),b(h);
        for(int i=0;i<h;++i){b[i]=w(i+1)*cur[i+1]%P;a[i]=w(i+1)*b[i]%P;}
        V num=mul(a,cur,h),sub=mul(b,b,h-1);
        for(int i=1;i<h;++i)num[i]=(num[i]+P-sub[i-1])%P;
        V nxt=mul(num,reciprocal(prev,h),h);
        if(j>=k-2)out[j-(k-2)]=w(nxt[n]+P-cur[n])*fac%P*fac%P;
        prev.swap(cur);cur.swap(nxt);
    }
}
'''

def one_particle(n, j):
    term = comb(n, j)**2 * factorial(n-j)
    total = term
    for h in range(j, n):
        term, rem = divmod(-term*(n-h)*(2*h)*(2*h+1),
                           (h+1)**2*(h+1-j)*(h+j))
        assert rem == 0
        total += term
    return total

def stats(label, triple, m):
    l,c,r = triple
    assert min(triple)>0
    num, den = c*c, l*r
    with localcontext() as ctx:
        ctx.prec = 25
        logscaled = m*m*(Decimal(num)/Decimal(den)).ln()
    print(label, "minor sign", (num>den)-(num<den),
          "floor(10^15 R)", 10**15*num//den, "m^2 log R", logscaled, flush=True)

m,k,B = 5,238,128  # floor(5a)=-12
n=m**6
start=monotonic()
with tempfile.TemporaryDirectory() as tmp:
    so=os.path.join(tmp,"edge.so")
    subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC","-x","c++","-","-o",so],
                   input=src,text=True,check=True)
    lib=ctypes.CDLL(so)
    buf=(ctypes.c_uint32*3)()
    ptr=ctypes.POINTER(ctypes.c_uint32)
    lib.masses.argtypes=[ctypes.c_int]*3+[ctypes.c_uint32,ptr]
    lib.toda.argtypes=[ctypes.c_int,ctypes.c_int,ptr]
    lib.masses.restype=lib.toda.restype=None
    check=998244353
    lib.toda(n,k,buf)
    direct=tuple(buf)
    print("m,n,k",m,n,k,"direct Toda at",check,direct,flush=True)
    bound=factorial(n)
    Q,p,count=1,2**27+1,0
    P=[0]*3
    while Q<=bound:
        while not isprime(p): p+=2*B
        assert p>n+k+2 and (n//B)*(p-1)**2<2**64 and B<=k-1
        lib.masses(n,k,B,p,buf)
        inv=pow(Q,-1,p)
        P=[x+Q*((y-x)*inv%p) for x,y in zip(P,buf)]
        Q*=p
        p+=2*B
        count+=1
        if count%2000==0:
            print("CRT primes",count,"elapsed seconds",round(monotonic()-start,1),flush=True)
    assert Q%check and tuple(x%check for x in P)==direct
    assert min(P)>0 and sum(P)<=bound
    U=tuple(one_particle(n,j) for j in (k-1,k,k+1))
    assert all(x<=u<=bound for x,u in zip(P,U))
    print("CRT primes",count,"bits Q,n!",Q.bit_length(),bound.bit_length(),flush=True)
    stats("exact LIS P",P,m)
    stats("one-particle U",U,m)
    if P[1]**2<=P[0]*P[2]:
        import sys
        sys.set_int_max_str_digits(0)
        print("P triple",P,"minor",P[1]**2-P[0]*P[2])
    print("seconds",round(monotonic()-start,1))
```
