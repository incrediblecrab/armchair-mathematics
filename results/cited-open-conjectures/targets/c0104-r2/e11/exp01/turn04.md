```python
import os, subprocess, tempfile, time
from pathlib import Path
from math import factorial, prod
from sympy import isprime, primitive_root

src = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Z=mpz_class;
using U=uint32_t;
using W=uint64_t;
#if defined(__AVX512F__)
constexpr int lanes=8;
#elif defined(__AVX2__)
constexpr int lanes=4;
#else
constexpr int lanes=2;
#endif
typedef double F __attribute__((vector_size(8*lanes)));
F spl(double x){F a;for(int i=0;i<lanes;i++)a[i]=x;return a;}
U P; double ip;
F red(F x){
    F q=x*spl(ip);
    for(int i=0;i<lanes;i++)q[i]=nearbyint(q[i]);
    return x-q*spl(P);
}
F pw(F x,U n){F a=spl(1);while(n){if(n&1)a=red(a*x);x=red(x*x);n>>=1;}return a;}
U mul(U a,U b){return W(a)*b%P;}
U powm(U x,U n){U a=1;while(n){if(n&1)a=mul(a,x);x=mul(x,x);n>>=1;}return a;}
U norm(double x){int a=(int)x;return a<0?a+int(P):a;}
constexpr int n=23;
int s,D,m0,L,C,plo,phi;
array<int,n> l,m;
using Mat=F[n][n];
struct Col{int p,h;};
vector<Col> cols;
struct Jet{F a,b,c;};

bool eval(F z,vector<vector<U>>& out,int ix){
    F one=spl(1),sum=red(one+z),iy=pw(sum,P-2),y=red(red(z*iy)*iy);
    Jet E[180];
    for(int k=1;k<=s+l.back()+m.back();k++){
        F a=one,b{},c{};
        for(int j=1;2*j<k;j++){
            F f=red(spl(j*(k-j))+spl((k-2*j)*(k-2*j))*y);
            c=red(f*c+spl(k)*b+a);b=red(f*b+spl(k)*a);a=red(f*a);
        }
        if(!(k&1)){c=red(spl(k/2)*c+b);b=red(spl(k/2)*b+a);a=red(spl(k/2)*a);}
        E[k]={a,b,c};
    }
    Mat A,B,T{},K,S1;
    F inv[n],det=one;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        auto &e=E[s+l[i]+m[j]];A[i][j]=e.a;B[i][j]=e.b;
    }
    for(int k=0;k<n;k++){
        for(int j=k;j<n;j++){
            F q=A[k][j];for(int h=0;h<k;h++)q-=A[k][h]*A[h][j];A[k][j]=red(q);
        }
        for(int a=0;a<lanes;a++)if(A[k][k][a]==0)return false;
        inv[k]=pw(A[k][k],P-2);det=red(det*A[k][k]);
        for(int i=k+1;i<n;i++){
            F q=A[i][k];for(int h=0;h<k;h++)q-=A[i][h]*A[h][k];
            A[i][k]=red(red(q)*inv[k]);
        }
    }
    for(int i=0;i<n;i++){
        T[i][i]=one;
        for(int j=0;j<i;j++){
            F q{};for(int h=j;h<i;h++)q-=A[i][h]*T[h][j];T[i][j]=red(q);
        }
    }
    for(int i=n-1;i>=0;i--)for(int j=0;j<n;j++){
        F q=T[i][j];for(int h=i+1;h<n;h++)q-=A[i][h]*T[h][j];
        T[i][j]=red(red(q)*inv[i]);
    }
    F tr{},tc{},tk{};
    for(int i=0;i<n;i++){
        F a{};
        for(int j=0;j<n;j++){
            F q{};for(int h=0;h<n;h++)q+=T[i][h]*B[h][j];
            K[i][j]=red(q);a+=T[i][j]*E[s+l[j]+m[i]].c;
        }
        tc+=red(a);tr+=K[i][i];
    }
    tr=red(tr);tc=red(tc);
    for(int i=0;i<n;i++){
        F a{};
        for(int j=0;j<n;j++){
            F q{};for(int h=0;h<n;h++)q+=K[i][h]*T[h][j];
            S1[i][j]=red(tr*T[i][j]-red(q));
            a+=K[i][j]*K[j][i];
        }
        tk+=red(a);
    }
    F d2=red(tc+red(tr*tr-red(tk))*spl((P+1)/2));
    F sh[3];sh[0]=red(det*pw(sum,m0));sh[1]=red(sh[0]*iy);sh[2]=red(sh[1]*iy);
    auto put=[&](int c,F val){for(int i=0;i<lanes;i++)out[c][ix+i]=norm(val[i]);};
    put(0,sh[0]);
    for(int p=plo;p<=phi;p++){
        F b0{},b1{},b2{};
        for(int i=0;i<n;i++){
            F t{},u{},v{};
            for(int j=0;j<n;j++){
                auto &e=E[p+l[j]];
                t+=T[i][j]*e.a;u+=T[i][j]*e.b;v+=S1[i][j]*e.a;
            }
            auto &e=E[s-p+m[i]];
            t=red(t);b0+=e.a*t;b1+=e.b*t;b2+=e.a*red(red(u)+red(v));
        }
        put(1+2*(p-plo),red(sh[1]*red(tr-red(b0))));
        put(2+2*(p-plo),red(sh[2]*red(d2-red(b1)-red(b2))));
    }
    return true;
}
void extract(vector<U>& a,int deg,U g,const vector<U>& iw,const vector<U>& ig){
    vector<U> f(L),b(deg/2+1);
    for(int k=0;k<C;k++){
        U* row=f.data()+128*k;
        for(int j=0;j<128;j++){
            unsigned rev=0;for(int u=0;u<7;u++)rev=(rev<<1)|((j>>u)&1);
            row[rev]=a[k+C*j];
        }
        for(int len=2;len<=128;len*=2)
            for(int i=0;i<128;i+=len)for(int j=0;j<len/2;j++){
                U x=row[i+j],y=mul(row[i+j+len/2],iw[j*(L/len)]);
                row[i+j]=(x+y)%P;row[i+j+len/2]=(x+P-y)%P;
            }
    }
    U il=powm(L,P-2),c=powm(g,L),ic=powm((1+P-mul(c,c))%P,P-2);
    for(int j=0;j<L;j++){
        W q=0;for(int k=0;k<C;k++)q+=W(f[128*k+(j%128)])*iw[k*j%L];
        a[j]=mul(q%P,mul(ig[j],il));
    }
    for(int j=0;j<=deg/2;j++){
        int k=deg-L-j;
        b[j]=k<0?a[j]:mul((a[j]+P-mul(c,a[k]))%P,ic);
    }
    a.swap(b);
}
struct CRT{Z mod;vector<Z> a;};
CRT merge(CRT x,CRT y){
    Z inv,t;
    if(!mpz_invert(inv.get_mpz_t(),x.mod.get_mpz_t(),y.mod.get_mpz_t()))throw runtime_error("CRT inverse");
    for(size_t j=0;j<x.a.size();j++){
        t=y.a[j]-x.a[j];t*=inv;mpz_mod(t.get_mpz_t(),t.get_mpz_t(),y.mod.get_mpz_t());
        mpz_addmul(x.a[j].get_mpz_t(),x.mod.get_mpz_t(),t.get_mpz_t());
    }
    x.mod*=y.mod;return x;
}
int main(int argc,char**argv){
    s=atoi(argv[1]);plo=atoi(argv[2]);phi=atoi(argv[3]);int probe=atoi(argv[4]);
    D=n*s;for(int i=0;i<n;i++){l[i]=i+24*(3*i>=n);m[i]=i+48*(3*i>=2*n);D+=l[i]+m[i];}
    m0=D-n;L=128*((m0/2+128)/128);C=L/128;
    cols.push_back({plo,0});
    for(int p=plo;p<=phi;p++)for(int h:{1,2})cols.push_back({p,h});
    Z bound;cin>>bound;Z modulus=1;vector<CRT> stack;
    int accepted=0,skips=0;U g;
    auto start=chrono::steady_clock::now();
    while(modulus<=2*bound){
        if(!(cin>>P>>g))throw runtime_error("too few primes");
        if(P>32000000 || (P-1)%L)throw runtime_error("unsafe prime");
        ip=1./P;
        U w=powm(g,(P-1)/L),v=powm(w,P-2),gi=powm(g,P-2);
        vector<U> iw(L,1),ig(L,1);for(int j=1;j<L;j++){iw[j]=mul(iw[j-1],v);ig[j]=mul(ig[j-1],gi);}
        vector<vector<U>> a(cols.size(),vector<U>(L));
        U z0=g;bool ok=true;
        for(int j=0;j<L;j+=lanes){
            F z;for(int i=0;i<lanes;i++){z[i]=z0;z0=mul(z0,w);}
            if(!eval(z,a,j)){ok=false;break;}
        }
        if(!ok){skips++;continue;}
        CRT now;now.mod=P;
        for(size_t k=0;k<cols.size();k++){
            extract(a[k],m0-cols[k].h,g,iw,ig);
            for(auto z:a[k])now.a.emplace_back(z);
        }
        modulus*=P;
        int k=0;while(k<(int)stack.size() && stack[k].mod!=0){
            now=merge(std::move(stack[k]),std::move(now));stack[k].mod=0;k++;
        }
        if(k==(int)stack.size())stack.push_back(std::move(now));else stack[k]=std::move(now);
        accepted++;
        if(probe && accepted==3){
            cout<<"probe s="<<s<<" L="<<L<<" primes="<<accepted<<" elapsed="
                <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;return 0;
        }
    }
    CRT res;
    for(auto& q:stack)if(q.mod!=0){
        if(res.mod==0)res=std::move(q);else res=merge(std::move(res),std::move(q));
    }
    if(res.mod!=modulus)throw runtime_error("CRT modulus mismatch");
    array<int,3> pos{},zero{};size_t ix=0;
    for(auto col:cols){
        int h=col.h,p=col.p,deg=m0-h;
        for(int v=0;v<=deg/2;v++){
            auto &a=res.a[ix++];if(a>modulus/2)a-=modulus;
            if(abs(a)>bound)throw runtime_error("coefficient outside rigorous bound");
            int mult=(deg==2*v?1:2)*(h==0?phi-plo+1:1);
            if(a<0){cout<<"CANDIDATE r,s,p,t,u,v,c = 24,"<<s<<","<<p<<","<<n+h<<","<<deg-v<<","<<v<<","<<a<<endl;return 3;}
            pos[h]+=mult*(a>0);zero[h]+=mult*(a==0);
            if(p==plo && h==2 && v==9)cout<<"sample at v=9 mod 1000000007 = "<<mpz_fdiv_ui(a.get_mpz_t(),1000000007)<<endl;
        }
    }
    cout<<"r,s,D,p-range=24,"<<s<<","<<D<<","<<plo<<".."<<phi
        <<" CRT primes="<<accepted<<" skipped="<<skips;
    for(int h=0;h<3;h++)cout<<" (+,0,-)="<<pos[h]<<","<<zero[h]<<",0";
    cout<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
'''
start=time.monotonic()
with tempfile.TemporaryDirectory() as d:
    d=Path(d)
    (d/"t.cpp").write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17","-fno-math-errno",
                    str(d/"t.cpp"),"-lgmpxx","-lgmp","-o",str(d/"t")],check=True)
    def job(s,probe):
        ns=[s+2*i+24*(3*i>=23)+48*(3*i>=46) for i in range(23)]
        m0=sum(ns)-23
        L=128*((m0//2+128)//128)
        # Convexity of (n-1)log(n+1) gives the sorted-pairing Leibniz bound.
        bound=factorial(24)*prod((k+1)**(k-1) for k in ns)
        inp=[str(bound)]
        for t in range(31999999//L,0,-1):
            p=L*t+1
            if isprime(p):
                inp.append(f"{p} {primitive_root(p)}")
                if len(inp)>= (8 if probe else bound.bit_length()//23+65):break
        return subprocess.run([str(d/"t"),str(s),"1",str(s-1),str(probe)],
                              input="\n".join(inp),text=True,check=True)
    import sys
    sys.set_int_max_str_digits(0)
    for s in (2,24,48):job(s,1)
    job(2,0)
```
