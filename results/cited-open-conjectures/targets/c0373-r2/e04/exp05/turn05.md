```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

source = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Z=mpz_class;
using Triple=array<Z,3>;
using Pair=array<Z,2>;
using Clock=chrono::steady_clock;
const auto started=Clock::now();
Z fac(long n){ Z v; mpz_fac_ui(v.get_mpz_t(),n); return v; }
Z exact(const Z& v,unsigned long d){
    Z a; mpz_divexact_ui(a.get_mpz_t(),v.get_mpz_t(),d); return a;
}
Triple solve(long l,long rr,const Z& u,const Z& v,const Z& z){
    Z a=exact((l*l-2*rr)*u+2*l*v+2*z,l*(l*l-4*rr));
    Z b=exact(l*a-u,2);
    return {a,b,l*b-rr*a-v};
}
struct Case{
    long m,n,k,R,lo,hi;
    Z w;
    vector<Z> tr,twice;
    explicit Case(long m):m(m),n(m*m),k(2*m),R(0),w(fac(n)){
        long d=0;
        while(true){
            long h=d+1;
            if(h*h*h*h*h*h>m*m*m*m*m) break;
            ++d;
        }
        k+=d;
        while((1L<<R)<n) ++R;
        lo=k-R-1; hi=k+R;
        tr.resize(hi-lo+1); twice.resize(tr.size());
    }
};
void trim(vector<Pair>& a){
    size_t bits=mpz_sizeinbase(a[0][1].get_mpz_t(),2);
    for(const auto& z:a) bits=min(bits,mpz_sizeinbase(z[1].get_mpz_t(),2));
    if(bits<=320) return;
    for(auto& z:a){
        mpz_fdiv_q_2exp(z[0].get_mpz_t(),z[0].get_mpz_t(),bits-320);
        mpz_cdiv_q_2exp(z[1].get_mpz_t(),z[1].get_mpz_t(),bits-320);
    }
}
long total_sites=0,total_entries=0;
void finish(const Case& c){
    assert(c.w==1);
    vector<Pair> a;
    for(size_t h=1;h<c.tr.size();++h){
        Z A=c.tr[h-1]-c.tr[h],p=c.twice[h-1]-c.twice[h];
        assert(A>0 && p>=0 && mpz_even_p(p.get_mpz_t()));
        Z lb=A-exact(p,2);
        a.push_back({max(Z(0),lb),A});
    }
    map<long,long> crossed;
    vector<array<Z,4>> q;
    long entries=0;
    for(long depth=0;!a.empty();++depth){
        trim(a);
        entries+=a.size();
        for(size_t h=0;h<a.size();++h){
            if(a[h][0]<=0){
                cout<<"UNRESOLVED m,depth,site "<<c.m<<" "<<depth<<" "
                    <<c.k+(long)h-(long)a.size()/2<<endl; return;
            }
        }
        vector<Pair> next;
        for(size_t h=1;h+1<a.size();++h){
            Z l=a[h-1][0]*a[h+1][0],u=a[h-1][1]*a[h+1][1];
            Z sl=a[h][0]*a[h][0],su=a[h][1]*a[h][1];
            if(8*u<=3*sl) crossed.emplace(c.k+(long)h-(long)a.size()/2,depth);
            if(h==a.size()/2) q.push_back({l,su,u,sl});
            next.push_back({sl-u,su-l});
        }
        a.swap(next);
    }
    long j=crossed.at(c.k);
    for(long i=0;i<j;++i) assert(8*q[i][0]>3*q[i][1]);
    for(size_t i=1;i<q.size();++i)
        assert(q[i-1][0]*q[i][3]>q[i][2]*q[i-1][1]);
    long L=crossed.begin()->first,U=crossed.rbegin()->first;
    assert(U-L+1==(long)crossed.size());
    total_sites+=crossed.size(); total_entries+=entries;
    const Z D=1000000000000L;
    cout<<c.m<<" "<<c.n<<" "<<c.k<<" "<<c.R<<" "<<entries<<" "<<L-c.k<<" "<<U-c.k
        <<" "<<j<<" "<<D*q[0][0]/q[0][1]<<" "<<D*q[j-1][0]/q[j-1][1]<<" "
        <<D*q[j][0]/q[j][1]<<" "<<(D*q[j][2]+q[j][3]-1)/q[j][3]<<" "
        <<chrono::duration_cast<chrono::seconds>(Clock::now()-started).count()<<endl;
}
int main(){
    vector<Case> cases;
    cases.emplace_back(36);
    for(long m=73;m<=100;++m) cases.emplace_back(m);
    for(long m:{104,108,112}) cases.emplace_back(m);
    long N=cases.back().n,H=cases.back().hi;
    vector<bool> use(H+1);
    for(const auto& c:cases) for(long r=c.lo;r<=c.hi;++r) use[r]=true;
    vector<Z> T(H+1),F(N+2),FF(N+2),V(N+2),W(N+2);
    vector<Triple> B(H+1),C(H+1);
    F[0]=1;
    constexpr long block=40;
    vector<array<Z,block>> tr(H+1),pa(H+1);
    cout<<"m n k R entries leftOffset rightOffset j 1e12*(q0LoFloor qPrevLoFloor qCrossLoFloor qCrossHiCeil) seconds"<<endl;
    for(long left=1;left<=N;left+=block){
        long right=min(N,left+block-1);
        for(long s=left;s<=right;++s){
            long ss=s*s,l=2*s,top=min(s-1,H+N-s);
            W[0]=2*(V[1]-V[0])+F[0];
            for(long r=1;r<=top;++r) W[r]=V[r-1]-2*V[r]+V[r+1]+F[r];
            V.swap(W);
            for(long r=0;r<=H;++r) if(use[r]){
                long rr=r*r;
                if(s==r+1) T[r]=1;
                if(s>r+1) T[r]=exact(-T[r]*((l-2)*(l-3)),(s-1-r)*(s-1+r));
                Z square=0;
                if(s>2*r){
                    Z f1=exact((s-1)*F[r],2);
                    Z f2=exact(((s-1)*(s-1)-rr)*F[r]+4*(s-1)*(s-1)*FF[r],3);
                    square=exact(2*(B[r][0]+s*C[r][0]),s);
                    B[r]=solve(l,rr,4*ss*F[r],4*ss*(f1-B[r][0]),4*ss*(f2-2*B[r][1]));
                    C[r]=solve(l,rr,B[r][0],B[r][1]-4*ss*C[r][0],B[r][2]-8*ss*C[r][1]);
                }
                tr[r][s-left]=T[r]; pa[r][s-left]=square-T[r]+V[r];
            }
            if(s==N) continue;
            const unsigned long beta=64*s*(s-1)*(s-1)*(s-1);
            for(long r=0;r<=min((s-1)/2,H+N-s);++r){
                long rr=r*r;
                auto dest=FF[r].get_mpz_t();
                mpz_mul_ui(dest,dest,beta);
                mpz_addmul_ui(dest,F[r].get_mpz_t(),2*s*(l-1)*(5*s*(s-1)+2-8*rr));
                mpz_divexact_ui(dest,dest,(ss-rr)*(ss-4*rr));
                mpz_neg(dest,dest);
            }
            if(s%2==0 && s/2<=H+N-s){
                auto dest=FF[s/2].get_mpz_t();
                mpz_bin_uiui(dest,s,s/2); mpz_mul(dest,dest,dest);
            }
            F.swap(FF);
        }
        for(auto& c:cases) if(left<=c.n){
            long e=min(c.n,right);
            Z w0=exact(c.w*(c.n-left+1),left*left),g=1;
            for(long s=left+1;s<=e;s++) g*=s;
            g*=g; mpz_gcd(g.get_mpz_t(),g.get_mpz_t(),w0.get_mpz_t());
            Z factor=w0/g;
            vector<Z> ws{g};
            for(long s=left;s<e;s++) ws.push_back(exact(ws.back()*(c.n-s),(s+1)*(s+1)));
            c.w=factor*ws.back();
            for(long r=c.lo;r<=c.hi;r++){
                Z u=0,v=0;
                for(size_t h=0;h<ws.size();h++){
                    mpz_addmul(u.get_mpz_t(),ws[h].get_mpz_t(),tr[r][h].get_mpz_t());
                    mpz_addmul(v.get_mpz_t(),ws[h].get_mpz_t(),pa[r][h].get_mpz_t());
                }
                mpz_addmul(c.tr[r-c.lo].get_mpz_t(),factor.get_mpz_t(),u.get_mpz_t());
                mpz_addmul(c.twice[r-c.lo].get_mpz_t(),factor.get_mpz_t(),v.get_mpz_t());
            }
            if(e==c.n) finish(c);
        }
    }
    cout<<"totals (including repeated m=36): "<<total_entries<<" "<<total_sites<<endl;
}
'''
with TemporaryDirectory() as td:
    src, exe = Path(td)/"screen.cpp", Path(td)/"screen"
    src.write_text(source)
    subprocess.run(["g++", "-std=c++17", "-O2", str(src), "-lgmpxx", "-lgmp", "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True)
```
