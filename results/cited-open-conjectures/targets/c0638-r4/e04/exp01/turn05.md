```python
from pathlib import Path
from tempfile import TemporaryDirectory
from math import comb
from fractions import Fraction
import subprocess, sys, time

sys.set_int_max_str_digits(20000)
source = r"""
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <algorithm>
#include <cassert>
using namespace std;
using Z=mpz_class;
using V=vector<Z>;

V one(int n,int k){
    V u(n+1),prev(5),v(5);
    for(long j=k;j<=n;j++){
        v[0]=0;
        for(int i=1;i<=4;i++) v[i]=j*v[i-1]-j*j*prev[i-1];
        Z rhs=v[3]+long(k)*(k-1)*v[2]-v[4]-j*j*(4*prev[2]+2*prev[1]);
        if(j==k) u[j]=1;
        else{
            Z den=Z(j)*j*(j-k)*(j+k-1);
            assert(mpz_divisible_p(rhs.get_mpz_t(),den.get_mpz_t()));
            mpz_divexact(u[j].get_mpz_t(),rhs.get_mpz_t(),den.get_mpz_t());
        }
        Z p=u[j];
        for(int i=0;i<=4;i++){v[i]+=p;p*=j;}
        swap(prev,v);
    }
    return u;
}

struct Transform{
    int n; unsigned long B; Z base; V powers;
    Transform(int nn):n(nn){
        Z f; mpz_fac_ui(f.get_mpz_t(),n);
        B=(mpz_sizeinbase(f.get_mpz_t(),2)+512+63)/64*64;
        base=Z(1)<<B;
        powers.push_back((base-1)*(base-1));
        for(int i=2;i<=n;i*=2) powers.push_back(powers.back()*powers.back());
    }
    Z pack(const V&w,int a,int s){
        if(s<=16){
            V c(2*s-1);
            for(int i=0;i<s;i++){
                unsigned long h=1;
                for(int j=0;j<=2*i;j++){
                    auto dst=c[s-1-i+j].get_mpz_t();
                    if(j%2) mpz_submul_ui(dst,w[a+i].get_mpz_t(),h);
                    else mpz_addmul_ui(dst,w[a+i].get_mpz_t(),h);
                    if(j<2*i) h=h*(2*i-j)/(j+1);
                }
            }
            Z p=0;
            for(int j=2*s-2;j>=0;j--){p<<=B;p+=c[j];}
            return p;
        }
        int d=1,i=0;while(2*d<s){d*=2;i++;}
        Z p=pack(w,a,d);p<<=B*(s-d);
        Z q=pack(w,a+d,s-d);
        mpz_addmul(p.get_mpz_t(),q.get_mpz_t(),powers.at(i).get_mpz_t());
        return p;
    }
    V operator()(const V&w){
        int m=n;while(m && w[m]==0)--m;
        Z bound=0;
        for(int i=0;i<=m;i++)bound+=abs(w[i])<<(2*i);
        assert(2*bound+2<base && GMP_NUMB_BITS==64);
        Z p=pack(w,0,m+1);
        mpz_fdiv_r_2exp(p.get_mpz_t(),p.get_mpz_t(),B*(2*m+1));
        V out(n+2);size_t used=mpz_size(p.get_mpz_t());
        const mp_limb_t* data=mpz_limbs_read(p.get_mpz_t());
        for(int l=0;l<=m;l++){
            size_t pos=(m+l)*(B/64);
            if(pos<used)mpz_import(out[l].get_mpz_t(),min<size_t>(B/64,used-pos),-1,sizeof(mp_limb_t),0,0,data+pos);
            if(pos && mpz_tstbit(p.get_mpz_t(),pos*64-1))out[l]++;
            if(mpz_tstbit(p.get_mpz_t(),pos*64+B-1))out[l]-=base;
        }
        return out;
    }
};
void tail(V&v){for(int i=int(v.size())-2;i>=0;i--)v[i]+=v[i+1];}
int main(){
    const int n=2048,a=127,b=176;
    Transform trans(n);
    V co(n+1);Z c=1;
    for(long m=0;m<=n;m++){co[m]=c*c;c=c*(n-m)/(m+1);}
    V left=one(n,a-1),mid=one(n,a);
    auto edge=[&](const V&u,const V&v){
        V w(n+1);
        for(long m=0;m<n;m++){
            long j=n-m;w[m]=co[m]*j*j*(u[j-1]-v[j-1]);
        }
        return trans(w);
    };
    V lastE=edge(left,mid);
    for(int k=a;k<=b;k++){
        V right=one(n,k+1),nextE=edge(mid,right),w(n+1),wd(n+1);
        for(long m=0;m<=n;m++){
            long j=n-m;w[m]=co[m]*mid[j];
            if(j)wd[m]=m*co[m]*(j*mid[j]-j*j*mid[j-1]);
        }
        V prod=trans(w),cross=trans(wd);tail(prod);tail(cross);
        Z sum=0;int nz=0;
        for(long l=k+1;l<=n;l++){
            long den=(l-k)*(l-k);
            Z sq=lastE[l]+nextE[l-1]-2*cross[l];
            assert(mpz_divisible_ui_p(sq.get_mpz_t(),den));
            Z pair=prod[l]-sq/den;
            assert(pair>=0 && pair<=mid[n] && (pair>0)==(k+l+1<=n));
            sum+=pair;nz+=(pair>0);
        }
        cout<<k<<" "<<nz<<" "<<mid[n]<<" "<<sum<<"\n";
        left.swap(mid);mid.swap(right);lastE.swap(nextE);
    }
}
"""

def direct_one(n, k):
    term = total = comb(2*n-1, n-k)
    for m in range(n, k, -1):
        term, r = divmod(term*m*m*(m-k)*(m+k-1), (n-m+1)*(2*m-1)*(2*m-2))
        assert not r
        total = term-total
    return total

with TemporaryDirectory(prefix="chen_") as tmp:
    path = Path(tmp)
    (path/"pairs.cpp").write_text(source)
    exe = str(path/"pairs")
    subprocess.run(["g++","-O3","-std=c++17",str(path/"pairs.cpp"),"-lgmpxx","-lgmp","-o",exe],check=True)
    t = time.monotonic()
    text = subprocess.check_output([exe], text=True, timeout=280)

n,a,b = 2048,127,176
u = {k:direct_one(n,k) for k in range(a-1,b+2)}
margins, errors, bad = {}, {}, []
nz_new = 0
for line in text.splitlines():
    k,z,c,s = map(int,line.split())
    assert k==a+len(margins) and c==u[k] and 0<=s<c
    gap = (c-s)**2-u[k-1]*u[k+1]
    margins[k] = Fraction(gap,c*c)
    errors[k] = Fraction(s,c)
    if gap<=0: bad.append(k)
    if k>a: nz_new += z
assert len(margins)==b-a+1

def scaled(v):
    return 10**24*v.numerator//v.denominator

assert scaled(margins[a])==22183515161596613039622
print("New centers: 128..176; overlap verified at 127. New nonzero pairs:",nz_new)
print("uncertified:",bad)
km = min(margins,key=margins.get)
print("minimum (k, floor(10^24 bound-gap/U^2)):",km,scaled(margins[km]))
print("strict decreases across 127..176, margin and correction:",
      *[sum(v[k]>v[k+1] for k in range(a,b)) for v in (margins,errors)],"of",b-a)
v = errors[b]
e = 0
while v<1:
    v*=10
    e+=1
print("last union correction/U lies in [q,q+1)*10^(-d), q,d:",
      (10**12*v.numerator)//v.denominator, e+12)
print("seconds:",round(time.monotonic()-t,2))
```
