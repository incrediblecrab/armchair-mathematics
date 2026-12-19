```python
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
from sympy import ZZ
from sympy.polys.rings import ring

# Generate the determinant polynomials and consume them in the SAME run.
R, t, y = ring("t,y", ZZ)
def deriv(p, k):
    return -t*t*p.diff(t) + (2-2*y*y-t*y)*p.diff(y) + 2*k*y*p

cpp = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using Z=mpz_class;
using V=vector<Z>;
using Terms=vector<vector<pair<int,Z>>>;

V counts(int k,int N,const Terms& terms) {
    int E=int(terms.size())-1, M=E+2;
    vector<V> buf(M,V(k+1));
    V F(N+1);
    Z den=1,den2,rem;
    for(int i=1;i<=E;i++) den*=i;
    for(int n=0;n<=N+E;n++) {
        V &t=buf[n%M];
        if(!n) t[0]=1;
        else {
            const V &old=buf[(n-1)%M];
            for(int j=k;j>=0;j--) {
                if(j) mpz_mul_ui(t[j].get_mpz_t(),old[j-1].get_mpz_t(),1UL*j*n*n);
                else t[j]=0;
                if(j<k) mpz_addmul_ui(t[j].get_mpz_t(),t[j+1].get_mpz_t(),k-j);
                mpz_divexact_ui(t[j].get_mpz_t(),t[j].get_mpz_t(),n);
            }
        }
        if(n<E) continue;
        int s=n-E;
        Z &f=F[s];
        for(int e=0;e<=E;e++) {
            if(e) f*=1UL*(s+e)*(s+e);
            for(const auto &[j,w]:terms[e])
                mpz_addmul(f.get_mpz_t(),buf[(s+e)%M][j].get_mpz_t(),w.get_mpz_t());
        }
        den2=den*den;
        mpz_tdiv_qr(f.get_mpz_t(),rem.get_mpz_t(),f.get_mpz_t(),den2.get_mpz_t());
        assert(rem==0 && f>0);
        den*=s+E+1;
        mpz_divexact_ui(den.get_mpz_t(),den.get_mpz_t(),s+1);
    }
    Z fact=1;
    for(int s=0;s<=k+1;s++) {
        if(s) fact*=s;
        assert(F[s]==fact-(s==k+1));
    }
    return F;
}

int main() {
    const int cap=5300,N=cap+3;
    vector<Terms> terms(21);
    ifstream in("terms");
    int k,e,j;
    Z c;
    while(in>>k>>e>>j>>c) {
        if(int(terms[k].size())<=e) terms[k].resize(e+1);
        terms[k][e].emplace_back(j,c);
    }
    V G(N+1); G[0]=1; // F_0
    V prevA=G,prevH(N);
    using Tally=array<array<int,3>,5>;
    vector<Tally> tally(cap+1,Tally{});
    int B=3693, anomalies=0;
    for(k=1;k<=20;k++) {
        V F=counts(k,N,terms[k]), A(N+1),H(N);
        for(int s=0;s<=N;s++) A[s]=F[s]-G[s];
        for(int s=0;s<N;s++) H[s]=A[s+1]-prevA[s];
        if(k==9) {
            cout<<"A(17,9) "<<A[17]<<endl;
            assert(A[17]==Z("4142847526101"));
        }
        if(k>=2) {
            long a=k*k,b=(k-1)*(k-1),C=a*a+b*b,K=a*b;
            auto J=[&](int s)->Z {return F[s]*F[s+2]-F[s+1]*F[s+1];};
            auto anchor=[&](int s) {
                Z v=J(s);
                return v>C*F[s]*G[s] && J(s+1)>K*v;
            };
            if(!anchor(cap)) {
                cout<<"cap insufficient at column "<<k<<endl;
                return 1;
            }
            int lo=-1,hi=cap;
            while(hi-lo>1) {
                int mid=(hi+lo)/2;
                if(anchor(mid)) hi=mid; else lo=mid;
            }
            assert(anchor(hi) && (hi==0 || !anchor(hi-1)));
            cout<<"k,u "<<k<<" "<<hi<<endl;
            B=max(B,hi);
        }
        auto record=[&](int s,int type,const Z &val,int expected) {
            int sign=sgn(val);
            tally[s][type][1+sign]++;
            if((sign!=expected || (type==1 && val!=1)) && ++anomalies<=12)
                cout<<"unexpected sign/value: s,k,type,sign "<<s<<" "<<k<<" "<<type<<" "<<sign<<endl;
        };
        for(int s=1;s<=cap;s++) {
            if(k>=2) {
                int type=s>=k?0:(s==k-1?1:2);
                record(s,type,prevA[s]*A[s+1]-A[s]*prevA[s+1],type==2?0:1);
                if(s>=k) record(s,3,H[s]*prevA[s]-prevH[s]*A[s],1);
            }
            if(s>=k) record(s,4,H[s+1]*A[s]-H[s]*A[s+1],
                            (k==1 || (s==2 && k==2))?0:1);
        }
        G.swap(F); prevA.swap(A); prevH.swap(H);
    }
    const char* names[]={"TP interior","TP edge","TP off support","L width","L size"};
    cout<<"B "<<B<<"; anomalies (even through "<<cap<<") "<<anomalies<<endl;
    for(int t=0;t<5;t++) {
        array<int,3> total{};
        for(int s=1;s<=B;s++) for(int i=0;i<3;i++) total[i]+=tally[s][t][i];
        cout<<names[t]<<" neg/zero/pos "<<total[0]<<" "<<total[1]<<" "<<total[2]<<endl;
    }
}
'''

with TemporaryDirectory() as d:
    pth = Path(d)
    with (pth/"terms").open("w") as out:
        prev, p = R.one, R.one
        for k in range(1,21):
            for (h,j),c in p.items():
                assert (h+j)%2==0 and 0<=j<=k
                print(k,(h+j)//2,j,c,file=out)
            if k<20:
                q = deriv(p,k)
                prev,p = p,(p*(deriv(q,k)+t*q)-q*q).exquo(4*prev)
    (pth/"check.cpp").write_text(cpp)
    subprocess.run(["g++","-O2","-std=c++17","check.cpp","-lgmpxx","-lgmp","-o","check"],
                   cwd=d,check=True)
    start=monotonic()
    subprocess.run(["./check"],cwd=d,check=True)
    print("verification seconds",round(monotonic()-start,2))
```
