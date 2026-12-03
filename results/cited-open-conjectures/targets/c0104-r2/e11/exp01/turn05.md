```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time

source = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Z=mpz_class; using U=uint32_t; using W=uint64_t;
#if defined(__AVX512F__)
constexpr int V=8;
#elif defined(__AVX2__)
constexpr int V=4;
#else
constexpr int V=2;
#endif
typedef double F __attribute__((vector_size(8*V)));
F spl(double a){F v;for(int i=0;i<V;i++)v[i]=a;return v;}
U P; double ip;
F red(F x){
    F q=x*spl(ip);
    for(int i=0;i<V;i++) q[i]=nearbyint(q[i]);
    return x-q*spl(P);
}
F power(F x,U e){F a=spl(1);while(e){if(e&1)a=red(a*x);x=red(x*x);e>>=1;}return a;}
U mul(U a,U b){return W(a)*b%P;}
U pw(U x,U e){U a=1;while(e){if(e&1)a=mul(a,x);x=mul(x,x);e>>=1;}return a;}
U canon(double t){int x=int(t);return x<0?x+int(P):x;}
bool prime(U p){if(p<3 || p%2==0)return p==2;for(U d=3;d*d<=p;d+=2)if(p%d==0)return false;return true;}
constexpr int n=23;
int s,D,m0,N,C,first,last,nc;
array<int,n> L,M;
struct Jet{F a,b,c;};
using Mat=F[n][n];

bool eval(F z,vector<vector<U>>& out,int ix){
    F f1=red(spl(1)+z),f2=red(f1*f1);
    Jet E[180];
    for(int k=1;k<=s+L.back()+M.back();k++){
        F a=spl(1),b{},c{},lin=red(spl(k)*f1);
        for(int h=1;2*h<k;h++){
            F f=red(spl(h*(k-h))*f2+spl((k-2*h)*(k-2*h))*z);
            c=red(f*c+lin*b+a);b=red(f*b+lin*a);a=red(f*a);
        }
        if(!(k&1)){
            F f=red(spl(k/2)*f1);c=red(f*c+b);b=red(f*b+a);a=red(f*a);
        }
        E[k]={a,b,c};
    }
    Mat A,B,T{},K,G;
    F det=spl(1),inv[n];
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        auto &e=E[s+L[i]+M[j]];A[i][j]=e.a;B[i][j]=e.b;
    }
    for(int k=0;k<n;k++){
        for(int j=k;j<n;j++){
            F q=A[k][j];for(int h=0;h<k;h++)q-=A[k][h]*A[h][j];A[k][j]=red(q);
        }
        for(int v=0;v<V;v++)if(A[k][k][v]==0)return false;
        inv[k]=power(A[k][k],P-2);det=red(det*A[k][k]);
        for(int i=k+1;i<n;i++){
            F q=A[i][k];for(int h=0;h<k;h++)q-=A[i][h]*A[h][k];
            A[i][k]=red(red(q)*inv[k]);
        }
    }
    for(int i=0;i<n;i++){
        T[i][i]=spl(1);
        for(int j=0;j<i;j++){
            F t{};for(int h=j;h<i;h++)t-=A[i][h]*T[h][j];T[i][j]=red(t);
        }
    }
    for(int i=n-1;i>=0;i--)for(int j=0;j<n;j++){
        F t=T[i][j];for(int h=i+1;h<n;h++)t-=A[i][h]*T[h][j];
        T[i][j]=red(red(t)*inv[i]);
    }
    F tr{},tc{},tk{};
    for(int i=0;i<n;i++){
        F a{};
        for(int j=0;j<n;j++){
            F q{};for(int h=0;h<n;h++)q+=T[i][h]*B[h][j];
            K[i][j]=red(q);a+=T[i][j]*E[s+L[j]+M[i]].c;
        }
        tc+=red(a);tr+=K[i][i];
    }
    tr=red(tr);tc=red(tc);
    for(int i=0;i<n;i++){
        F a{};
        for(int j=0;j<n;j++){
            F q{};for(int h=0;h<n;h++)q+=K[i][h]*T[h][j];
            G[i][j]=red(tr*T[i][j]-red(q));a+=K[i][j]*K[j][i];
        }
        tk+=red(a);
    }
    F d2=red(tc+red(tr*tr-red(tk))*spl((P+1)/2));
    auto put=[&](int k,F f){for(int v=0;v<V;v++)out[k][ix+v]=canon(f[v]);};
    put(0,det);
    for(int p=first;p<=last;p++){
        F b0{},b1{},b2{};
        for(int i=0;i<n;i++){
            F t{},u{},v{};
            for(int j=0;j<n;j++){
                auto &e=E[p+L[j]];
                t+=T[i][j]*e.a;u+=T[i][j]*e.b;v+=G[i][j]*e.a;
            }
            auto &e=E[s-p+M[i]];
            t=red(t);b0+=e.a*t;b1+=e.b*t;b2+=e.a*red(red(u)+red(v));
        }
        put(1+2*(p-first),red(det*red(tr-red(b0))));
        put(2+2*(p-first),red(det*red(d2-red(b1)-red(b2))));
    }
    return true;
}
void extract(vector<U>& a,int deg,U g,const vector<U>& iw,const vector<U>& ig){
    vector<U> f(N),b(deg/2+1);
    for(int k=0;k<C;k++){
        U* row=f.data()+128*k;
        for(int j=0,r=0;j<128;j++){
            row[r]=a[k+C*j];
            if(j<127){int bit=64;while(r&bit){r^=bit;bit>>=1;}r^=bit;}
        }
        for(int len=2;len<=128;len*=2)
            for(int i=0;i<128;i+=len)for(int j=0;j<len/2;j++){
                U x=row[i+j],y=mul(row[i+j+len/2],iw[j*(N/len)]);
                row[i+j]=(x+y)%P;row[i+j+len/2]=(x+P-y)%P;
            }
    }
    U il=pw(N,P-2),c=pw(g,N),ic=pw((1+P-mul(c,c))%P,P-2);
    for(int j=0;j<N;j++){
        W q=0;for(int k=0;k<C;k++)q+=W(f[128*k+(j%128)])*iw[k*j%N];
        a[j]=mul(q%P,mul(ig[j],il));
    }
    for(int j=0;j<=deg/2;j++){
        int k=deg-N-j;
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
    s=atoi(argv[1]);first=atoi(argv[2]);last=atoi(argv[3]);nc=1+2*(last-first+1);
    D=n*s;Z bound;mpz_fac_ui(bound.get_mpz_t(),24);
    for(int i=0;i<n;i++){
        L[i]=i+24*(3*i>=n);M[i]=i+48*(3*i>=2*n);D+=L[i]+M[i];
        Z b;int k=s+L[i]+M[i];
        mpz_ui_pow_ui(b.get_mpz_t(),k+1,k-1);bound*=b;
    }
    m0=D-n;N=128*((m0/2+128)/128);C=N/128;
    Z mod=1;vector<CRT> st;
    int accepted=0,skips=0,retries=0;
    auto start=chrono::steady_clock::now();
    auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    cout<<"start s="<<s<<" N="<<N<<" primes needed ~"<<mpz_sizeinbase(bound.get_mpz_t(),2)/24<<endl;
    for(int candidate=(31999999/N)*N+1;mod<=2*bound;candidate-=N){
        if(candidate<1000000)throw runtime_error("ran out of primes");
        if(!prime(candidate))continue;
        P=candidate;ip=1./P;
        U w=0;
        for(U j=2;!w;j++){
            U v=pw(j,(P-1)/N);
            if(pw(v,N/2)==1)continue;
            bool ok=true;
            for(int h=3;h<=C;h+=2)if(N%h==0 && pw(v,N/h)==1){ok=false;break;}
            if(ok)w=v;
        }
        vector<vector<U>> spare(nc,vector<U>(V)),a(nc,vector<U>(N));
        F ztest;for(int i=0;i<V;i++)ztest[i]=i%2;
        if(!eval(ztest,spare,0)){skips++;continue;}
        U rnd=12345+P,g=0,wi=pw(w,P-2);
        for(int trial=0;trial<10;trial++){
            rnd=rnd*1664525u+1013904223u;
            U sh=2+rnd%(P-3);
            if(pw(sh,2*N)==1)continue;
            U x=sh;bool ok=true;
            for(int j=0;j<N;j+=V){
                F z;for(int i=0;i<V;i++){z[i]=x>P/2?int(x)-int(P):int(x);x=mul(x,w);}
                if(!eval(z,a,j)){ok=false;break;}
            }
            if(ok){g=sh;break;}retries++;
        }
        if(!g){skips++;continue;}
        vector<U> iw(N,1),ig(N,1);U gi=pw(g,P-2);
        for(int j=1;j<N;j++){iw[j]=mul(iw[j-1],wi);ig[j]=mul(ig[j-1],gi);}
        CRT now;now.mod=P;
        for(int k=0;k<nc;k++){
            int h=k?1+(k-1)%2:0,deg=m0-h;
            extract(a[k],deg,g,iw,ig);
            W total=0;
            for(int j=0;j<=deg/2;j++)total+=W(2-(2*j==deg))*a[k][j];
            if(a[k][0]!=spare[k][0] || total%P!=spare[k][1]){
                cerr<<"s="<<s<<" pmod="<<P<<" column="<<k<<" z=0: "<<a[k][0]<<" vs "<<spare[k][0]
                    <<"; z=1: "<<total%P<<" vs "<<spare[k][1]<<endl;
                throw runtime_error("spare evaluation mismatch");
            }
            for(U z:a[k])now.a.emplace_back(z);
        }
        mod*=P;
        int k=0;while(k<(int)st.size() && st[k].mod!=0){
            now=merge(std::move(st[k]),std::move(now));st[k].mod=0;k++;
        }
        if(k==(int)st.size())st.push_back(std::move(now));else st[k]=std::move(now);
        accepted++;
        if(accepted%128==0)cout<<"s="<<s<<" primes="<<accepted<<" elapsed="<<elapsed()<<endl;
    }
    CRT res;
    for(auto& q:st)if(q.mod!=0){
        if(res.mod==0)res=std::move(q);else res=merge(std::move(res),std::move(q));
    }
    if(res.mod!=mod)throw runtime_error("bad modulus");
    array<int,3> pos{},zero{};size_t ix=0;Z half=mod/2;
    for(int k=0;k<nc;k++){
        int h=k?1+(k-1)%2:0,deg=m0-h,p=k?first+(k-1)/2:first;
        for(int v=0;v<=deg/2;v++){
            auto &a=res.a[ix++];if(a>half)a-=mod;
            if(abs(a)>bound)throw runtime_error("coefficient exceeds bound");
            if(a<0){
                cout<<"CANDIDATE r,s,p,t,u,v,c = 24,"<<s<<","<<p<<","<<n+h<<","<<deg-v<<","<<v<<","<<a<<endl;
                return 3;
            }
            int mult=(deg==2*v?1:2)*(h==0?last-first+1:1);
            pos[h]+=mult*(a>0);zero[h]+=mult*(a==0);
            if(p==first && h==2 && v==9)cout<<"sample v=9 residue (1000000007): "<<mpz_fdiv_ui(a.get_mpz_t(),1000000007)<<endl;
        }
    }
    cout<<"COMPLETE r,s,D=24,"<<s<<","<<D<<" p="<<first<<".."<<last
        <<" CRT primes="<<accepted<<" skipped="<<skips<<" coset retries="<<retries;
    for(int h=0;h<3;h++)cout<<" (+,0,-)="<<pos[h]<<","<<zero[h]<<",0";
    cout<<" seconds="<<elapsed()<<endl;
}
'''
with TemporaryDirectory() as d:
    d=Path(d)
    (d/"rank.cpp").write_text(source)
    subprocess.run(["g++","-O3","-march=native","-std=c++17","-ffp-contract=off",
                    str(d/"rank.cpp"),"-lgmpxx","-lgmp","-o",str(d/"rank")],check=True)
    for s in (2,24,48):
        result=subprocess.run([str(d/"rank"),str(s),"1",str(s-1)])
        if result.returncode:
            break
```
