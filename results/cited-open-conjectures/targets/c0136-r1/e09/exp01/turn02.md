```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <vector>
using namespace std;
using Z = mpz_class;
int v5(int a) { assert(a>0); int v=0; while(a%5==0) {a/=5; ++v;} return v; }
int fv(int n) { int v=0; while(n) {n/=5; v+=n;} return v; }
Z inv(const Z& a,const Z& mod) {
    Z b; assert(mpz_invert(b.get_mpz_t(),a.get_mpz_t(),mod.get_mpz_t())); return b;
}
void reduce(Z& a,const Z& mod) {mpz_mod(a.get_mpz_t(),a.get_mpz_t(),mod.get_mpz_t());}
struct Shape {
    int off[52][78]{}, size=0;
    explicit Shape(int W) {
        for(int s=0;3*s<=W;s++) for(int r=0;3*s+2*r<=W;r++) {
            off[s][r]=size; size+=W-3*s-2*r+1;
        }
    }
    int id(int m,int r,int s) const {return off[s][r]+m;}
};
struct Entry {int m,r,s; Z z;};
int main(int argc,char** argv) {
    auto start=chrono::steady_clock::now();
    const int G=50;
    int t[51]{},K[51]{},loss[51]{};
    // Z_j = 5^(g+t[g]) <tau_0^j tau_2^m tau_3^r tau_4^s tau_d> / (m!r!s!).
    // All Z_j are 5-integral since m+r+s <= 3g+2 and v5((3g+2)!) <= g.
    K[G]=G+9;
    for(int g=0;g<=G;g++) t[g]=g/2+fv(g/2);
    for(int g=G;g>=1;--g) {
        for(int M=0;M<=3*g-2;M++) loss[g]=max(loss[g],v5(2*g+M));
        int q=K[g]+loss[g];
        K[g-1]=max(K[g-1],q-(1+t[g]-t[g-1]));
        for(int h=1;h<g;h++) {
            int need=q-(t[g]-t[h]-t[g-h]);
            K[g-h]=max(K[g-h],need);
            K[h]=max(K[h],need+v5(3*h-1));
        }
    }
    vector<Z> five(2+*max_element(K,K+51)+4,1),fact(155,1);
    for(int i=1;i<(int)five.size();i++) five[i]=5*five[i-1];
    for(int i=1;i<(int)fact.size();i++) fact[i]=i*fact[i-1];
    vector<Shape> shape;
    for(int g=0;g<=G;g++) shape.emplace_back(3*g+2);
    vector<vector<Z>> two(51);
    vector<vector<Entry>> pure(51);
    vector<Z> prev4(shape[0].size);
    for(int r=0;r<=1;r++) for(int m=0;m+2*r<=2;m++) {
        int d=2-m-2*r;
        Z den=fact[d]*fact[m]*fact[r]*(1<<m)*(r?6:1);
        prev4[shape[0].id(m,r,0)]=fact[2+m+r]*inv(den,five[K[0]])%five[K[0]];
    }
    for(int g=1;g<=G;g++) {
        const auto& A=shape[g]; int W=3*g-2, q=K[g]+loss[g];
        const Z &mod=five[K[g]], &pre=five[q];
        vector<Z> a(A.size),b(A.size);
        // Ordinary convolution in the three exponential-generating-function indices.
        for(int h=1;h<g;h++) {
            int k=g-h, L=3*k-1;
            const auto& R=shape[k]; const auto& right=two[k];
            const Z& mult=five[t[g]-t[h]-t[k]];
            for(const auto& e:pure[h]) {
                Z left=e.z*mult; reduce(left,pre); if(left==0) continue;
                for(int s=0;3*s<=L;s++) for(int r=0;2*r+3*s<=L;r++) {
                    int n=L-2*r-3*s+1;
                    Z* dst=a.data()+A.id(e.m,e.r+r,e.s+s);
                    const Z* src=right.data()+R.id(0,r,s);
                    for(int m=0;m<n;m++)
                        mpz_addmul(dst[m].get_mpz_t(),left.get_mpz_t(),src[m].get_mpz_t());
                }
            }
        }
        vector<Z> invN(W+1);
        vector<unsigned> divN(W+1,1);
        for(int M=0;M<=W;M++) {
            int N=2*g+M;
            while(N%5==0) {N/=5; divN[M]*=5;}
            invN[M]=inv(Z(12*N),mod);
        }
        const Z& handle=five[1+t[g]-t[g-1]];
        for(int s=0;3*s<=W;s++) for(int r=0;2*r+3*s<=W;r++)
            for(int m=0;m+2*r+3*s<=W;m++) {
                int M=m+r+s; Z& z=a[A.id(m,r,s)];
                z=12*z+handle*prev4[shape[g-1].id(m,r,s)];
                assert(mpz_divisible_ui_p(z.get_mpz_t(),divN[M]));
                mpz_divexact_ui(z.get_mpz_t(),z.get_mpz_t(),divN[M]);
                z*=invN[M];
                if(m) z-=(2*g+M-2)*a[A.id(m-1,r,s)];
                if(r) z-=(m+1)*a[A.id(m+1,r-1,s)];
                if(s) z-=(r+1)*a[A.id(m,r+1,s-1)];
                reduce(z,mod);
            }
        Z check,c24;
        mpz_ui_pow_ui(c24.get_mpz_t(),24,g);
        check=c24*fact[g]*a[A.id(0,0,0)]-five[g+t[g]];
        reduce(check,mod); assert(check==0);
        if(g==G) {
            Z unit(argv[1]);
            auto residue=[&](int m,int r,int s)->long {
                Z z=a[A.id(m,r,s)]*fact[m]*fact[r]*fact[s];
                assert(mpz_divisible_p(z.get_mpz_t(),five[g].get_mpz_t()));
                z/=five[g]; z%=five[9]; return z.get_si(); // 5^31 I mod 5^9
            };
            long witness=residue(24,2,0);
            Z x=unit*witness; x%=five[7];
            assert(x==62500 && witness%78125==62500);
            cout<<"check T100*I mod 5^7 = "<<x<<", 5^25*I mod 5 = "
                <<(witness/15625)%5<<endl;
            int counts[2][10]{},total[2]{},examples[2]{},excess=0;
            auto record=[&](int m,int r,int s,int d,int group,long z) {
                int v=z?v5(z):9; ++counts[group][v]; ++total[group];
                if(v<6) {
                    ++excess;
                    if(excess<=100) cout<<"EXCESS m r s d (d=0 means absent): "
                        <<m<<" "<<r<<" "<<s<<" "<<d<<" ; 5^31 I mod 5^9 = "<<z<<endl;
                }
                if(v==6 && examples[group]++<3)
                    cout<<"new sharp m r s d: "<<m<<" "<<r<<" "<<s<<" "<<d
                        <<" ; 5^25 I mod 125 = "<<z/15625<<endl;
            };
            for(int s=0;3*s<=143;s++) for(int r=0;2*r+3*s<=143;r++)
                for(int m=0;m+2*r+3*s<=143;m++)
                    if(r+s+1>3) record(m,r,s,148-m-2*r-3*s,0,residue(m,r,s));
            for(int s=0;s<=49;s++) for(int r=0;2*r+3*s<=147;r++) if(r+s>3) {
                int m=147-2*r-3*s;
                long z=s?residue(m,r,s-1):residue(m,r-1,s);
                if(r) assert(z==residue(m,r-1,s));
                if(m) assert(z==residue(m-1,r,s));
                record(m,r,s,0,1,z);
            }
            assert(total[0]==86480 && total[1]==1865);
            for(int i=0;i<2;i++) {
                cout<<"group "<<i<<" total "<<total[i]<<" counts for v5(5^31 I)=0..8, >=9:";
                for(int n:counts[i]) cout<<" "<<n;
                cout<<endl;
            }
            cout<<"new profiles nonzero mod 15625: "<<excess<<endl;
            break;
        }
        for(int j=1;j<=4;j++) {
            int L=W+j;
            for(int s=0;3*s<=L;s++) for(int r=0;2*r+3*s<=L;r++)
                for(int m=0;m+2*r+3*s<=L;m++) {
                    int id=A.id(m,r,s);
                    Z& z=b[id]; z=(m+2*r+3*s<L)?a[id]:Z(0);
                    if(m) z+=(2*g+j+m+r+s-3)*a[A.id(m-1,r,s)];
                    if(r) z+=(m+1)*a[A.id(m+1,r-1,s)];
                    if(s) z+=(r+1)*a[A.id(m,r+1,s-1)];
                    reduce(z,mod);
                }
            a.swap(b);
            if(j==2) two[g]=a;
        }
        prev4=move(a);
        // Remove one mark of smallest 5-valuation to get the pure two-zero factor.
        // Its multiplicity divides Z_2 in Z_5 up to a unit; precision loss <= v5(3g-1).
        int L=3*g-1;
        for(int s=0;3*s<=L;s++) for(int r=0;2*r+3*s<=L;r++) {
            int m=L-2*r-3*s;
            array<int,3> c{m,r,s}; int i=-1;
            for(int k=0;k<3;k++) if(c[k] && (i<0 || v5(c[k])<v5(c[i]))) i=k;
            int n=c[i]--,v=v5(n); assert(v<=v5(L));
            Z z=two[g][A.id(c[0],c[1],c[2])];
            assert(mpz_divisible_p(z.get_mpz_t(),five[v].get_mpz_t()));
            z/=five[v]; const Z& prec=five[K[g]-v];
            z*=inv(Z(n)/five[v],prec); reduce(z,prec);
            pure[g].push_back({m,r,s,move(z)});
        }
        if(g%10==0) cout<<"completed lower genus "<<g<<" at "
            <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" s"<<endl;
    }
}
'''
def mink(n):
    v=1
    for p in range(2,n+2):
        if any(p%q==0 for q in range(2,int(p**0.5)+1)):
            continue
        a=p-1
        while a<=n:
            v*=p**(n//a)
            a*=p
    return v

with TemporaryDirectory(dir=".") as tmp:
    path=Path(tmp).resolve()
    (path/"kdv.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17",str(path/"kdv.cpp"),"-lgmpxx","-lgmp","-o",str(path/"kdv")],check=True)
    subprocess.run([str(path/"kdv"),str(mink(100)//5**31 % 5**9)],check=True)
```
