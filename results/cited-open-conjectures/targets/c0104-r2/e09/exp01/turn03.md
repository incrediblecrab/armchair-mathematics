```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time

# At rank 16, pack y=ab at a+b=1 instead of packing a at b=1.
# Pairing h with n-h halves the packed degree. At each x-degree t,
# y^j stands for (ab)^j (a+b)^(D-t-2j); undo this before testing signs.
src = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Z=mpz_class;
using Clock=chrono::steady_clock;
void need(bool b,const char* msg){if(!b)throw runtime_error(msg);}
Z power(const Z& x,int n){Z y;mpz_pow_ui(y.get_mpz_t(),x.get_mpz_t(),n);return y;}
void divex(Z& x,const Z& y){need(y!=0,"zero pivot");mpz_divexact(x.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());}
void submul(Z& x,const Z& y,const Z& z){mpz_submul(x.get_mpz_t(),y.get_mpz_t(),z.get_mpz_t());}
struct Hole{int h,k,D,w,g;FILE* f;};

vector<Z> eval(int r,int s,int x,const Z& B){
    vector<Z> p(2*r+s+1);p[0]=1;
    for(int n=1;n<=2*r+s;++n){
        p[n]=x;
        if(n%2==0)p[n]*=x+n/2;
        for(int h=1;2*h<n;++h)
            p[n]*=(B*((n-2*h)*(n-2*h))+(x*x+n*x+h*(n-h)));
    }
    vector<vector<Z>> A(r,vector<Z>(r+2));
    for(int i=0;i<r;++i)for(int j=0;j<r+2;++j)A[i][j]=p[s+i+j];
    Z prev=1,z;
    for(int k=0;k<r-1;++k){
        for(int i=k+1;i<r;++i)for(int j=k+1;j<r+2;++j){
            z=A[k][k]*A[i][j];submul(z,A[i][k],A[k][j]);
            if(k)divex(z,prev);
            A[i][j].swap(z);
        }
        prev=A[k][k];
    }
    const Z& det=A[r-1][r-1];
    vector<array<Z,2>> U(r);
    for(int i=r-1;i>=0;--i)for(int e=0;e<2;++e){
        z=det*A[i][r+e];
        for(int j=i+1;j<r;++j)submul(z,A[i][j],U[j][e]);
        divex(z,A[i][i]);U[i][e].swap(z);
    }
    vector<Z> out;
    for(int h=0;h<=r;++h)for(int k=h+1;k<=r+1;++k){
        if(h==r)z=det;
        else if(k>=r){z=U[h][r+1-k];if((r-1-h)%2)z=-z;}
        else{z=U[h][0]*U[k][1];submul(z,U[h][1],U[k][0]);divex(z,det);
             if((h+k+1)%2)z=-z;}
        out.push_back(z);
    }
    return out;
}

vector<Z> interp(vector<Z> v){
    int g=int(v.size())-1;vector<Z> a(g+1),c(g+1);Z fac=1;
    for(int k=0;k<=g;++k){
        if(k)fac*=k;
        need(mpz_divisible_p(v[0].get_mpz_t(),fac.get_mpz_t()),"nonintegral interpolation");
        a[k]=v[0];divex(a[k],fac);
        for(int j=0;j<g-k;++j)v[j]=v[j+1]-v[j];
    }
    c[0]=a[g];
    for(int k=g-1;k>=0;--k){
        for(int j=g-k;j>=1;--j)c[j]=c[j-1]-(k+1)*c[j];
        c[0]=a[k]-(k+1)*c[0];
    }
    return c;
}
void run(int r,int s){
    auto start=Clock::now();
    auto sec=[&](){return chrono::duration<double>(Clock::now()-start).count();};
    int d=r*(r-1)/2,L=2*d+2*r+r*s,X=0,nmax=2*r+s;
    vector<Hole> holes;
    for(int h=0;h<=r;++h)for(int k=h+1;k<=r+1;++k){
        int D=d+r*s+(r+1)*(r+2)/2-h-k,w=r-(s==0&&h!=0);
        // Shape weight m<d vanishes: its coefficient alternates in both
        // index lists and has index degree <=2m, less than deg(V(I)V(J)).
        int g=D-d-w;X=max(X,g+2);
        FILE* f=tmpfile();need(f!=nullptr,"scratch open");
        holes.push_back({h,k,D,w,g,f});
    }
    Z fac;mpz_fac_ui(fac.get_mpz_t(),r);
    // Each paired factor at y=1 is <=(X+nmax)^2. Hence this
    // permanent bound controls absolute monomial coefficients, including
    // after dividing out x^w: each permutation product is divisible by it.
    Z bound=2*fac*power(Z(X+nmax),L);
    unsigned bits=mpz_sizeinbase(bound.get_mpz_t(),2);
    Z B=Z(1)<<bits;
    cout<<"START "<<r<<" "<<s<<" x points "<<X<<" radix bits "<<bits<<endl;
    for(int x=1;x<=X;++x){
        auto z=eval(r,s,x,B);
        for(size_t j=0;j<holes.size();++j){
            auto& H=holes[j];if(x>H.g+2)continue;
            Z den=power(Z(x),H.w);
            need(mpz_divisible_p(z[j].get_mpz_t(),den.get_mpz_t()),"x factor");
            divex(z[j],den);
            need(mpz_out_raw(H.f,z[j].get_mpz_t())!=0,"scratch write");
        }
        if(x%40==0)cout<<"POINT "<<r<<" "<<s<<" "<<x<<" seconds "<<sec()<<endl;
    }
    vector<vector<Z>> C(L+1);
    for(int n=0;n<=L;++n){
        C[n].resize(n+1);C[n][0]=C[n][n]=1;
        for(int j=1;j<n;++j)C[n][j]=C[n-1][j-1]+C[n-1][j];
    }
    long pos=0,zero=0,unexpected=0,auxneg=0;
    Z minimum=0,sample=0,interior=0,low_sample=0;
    array<int,5> arg{};
    for(auto& H:holes){
        rewind(H.f);vector<Z> v(H.g+1);Z spare;
        for(auto& z:v)need(mpz_inp_raw(z.get_mpz_t(),H.f)!=0,"scratch read");
        need(mpz_inp_raw(spare.get_mpz_t(),H.f)!=0,"spare read");
        fclose(H.f);
        auto c=interp(move(v));Z check=0;
        for(int i=H.g;i>=0;--i)check=check*(H.g+2)+c[i];
        need(check==spare,"spare evaluation");
        for(int t=0;t<=H.D-d-7;++t){
            int m=H.D-t;
            if(t<H.w){zero+=max(0,m-17);continue;}
            Z q=c.at(t-H.w);
            vector<Z> e(m/2+1);
            for(auto& z:e){
                mpz_fdiv_r_2exp(z.get_mpz_t(),q.get_mpz_t(),bits);
                mpz_fdiv_q_2exp(q.get_mpz_t(),q.get_mpz_t(),bits);
                if(mpz_tstbit(z.get_mpz_t(),bits-1)){z-=B;++q;}
                auxneg+=(z<0);
            }
            need(q==0,"packed degree");
            for(int u=9;2*u<=m;++u){
                int v=m-u,mult=1+(u!=v);Z z=0;
                for(int j=0;j<=u;++j)
                    mpz_addmul(z.get_mpz_t(),e[j].get_mpz_t(),C[m-2*j][u-j].get_mpz_t());
                if(z<0){
                    cout<<"NEGATIVE CANDIDATE r s h k t u v value "
                        <<r<<" "<<s<<" "<<H.h<<" "<<H.k<<" "<<t<<" "<<u<<" "<<v<<" "<<z<<endl;
                    exit(10);
                }
                if(z==0){zero+=mult;unexpected+=mult;}
                else{
                    pos+=mult;
                    if(minimum==0||z<minimum){minimum=z;arg={H.h,H.k,t,u,v};}
                }
                if(H.h==2&&H.k==r-1){
                    if(m==d+7&&u==9)sample=z;
                    if(m==d+7&&u==m/3)interior=z;
                    if(t==H.w&&u==m/3)low_sample=z;
                }
            }
        }
    }
    cout<<"RESULT "<<r<<" "<<s<<" minors "<<holes.size()<<" pos "<<pos<<" zero "<<zero
        <<" neg 0 unexpected "<<unexpected<<" auxiliary_negative "<<auxneg
        <<" minimum "<<minimum<<" at h k t u v";
    for(auto i:arg)cout<<" "<<i;
    cout<<"\nsamples h=2 k=r-1: (m=d+7,u=9) "<<sample<<" (m=d+7,u=floor(m/3)) "
        <<interior<<" (t=w,u=floor(m/3)) "<<low_sample<<"\nseconds "<<sec()<<endl;
}
int main(int argc,char** argv){run(atoi(argv[1]),atoi(argv[2]));}
'''
with TemporaryDirectory(prefix="sgs_paired_") as folder:
    root = Path(folder)
    (root/"paired.cpp").write_text(src)
    exe = str(root/"paired")
    start = time.monotonic()
    subprocess.run(["g++", "-O3", "-std=c++17", str(root/"paired.cpp"),
                    "-lgmpxx", "-lgmp", "-o", exe], check=True)
    subprocess.run([exe, "8", "0"], check=True)
    before = time.monotonic()
    subprocess.run([exe, "16", "0"], check=True)
    elapsed = time.monotonic() - before
    if time.monotonic()-start + 1.65*elapsed < 286:
        subprocess.run([exe, "16", "1"], check=True)
    else:
        print("Rank 16, shift 1 reserved for a separate run.", flush=True)
```
