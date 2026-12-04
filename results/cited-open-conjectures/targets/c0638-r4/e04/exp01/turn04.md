```python
from pathlib import Path
from tempfile import TemporaryDirectory
from math import comb, factorial
from fractions import Fraction
from collections import Counter
import subprocess, sys, time

sys.set_int_max_str_digits(20000)
source = r"""
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <cmath>
using namespace std;
using Z=mpz_class;
using V=vector<Z>;

// u[j]=(j!)^2 [t^j] exp(t) K(k-1,k-1).
V one(int n,int k){
    V u(n+1),prev(5),v(5);
    for(long j=k;j<=n;j++){
        v[0]=0;
        for(int i=1;i<=4;i++) v[i]=j*v[i-1]-j*j*prev[i-1];
        Z rhs=v[3]+long(k)*(k-1)*v[2]-v[4]-j*j*(4*prev[2]+2*prev[1]);
        if(j==k) u[j]=1;
        else {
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

// The l-th Laurent coefficient of (z+1/z-2)^m equals
// (m!)^2 [t^m] J_l(2 sqrt(t))^2.
struct Transform{
    int n; unsigned long B; Z base; V powers;
    Transform(int nn):n(nn){
        Z f; mpz_fac_ui(f.get_mpz_t(),n);
        B=(mpz_sizeinbase(f.get_mpz_t(),2)+6*(long)ceil(sqrt(n))+96+63)/64*64;
        base=Z(1)<<B;
        powers.push_back((base-1)*(base-1));
        for(int i=2;i<n;i*=2) powers.push_back(powers.back()*powers.back());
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
                    if(j<2*i)h=h*(2*i-j)/(j+1);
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
        assert(2*bound+2<base);
        Z p=pack(w,0,m+1);
        mpz_fdiv_r_2exp(p.get_mpz_t(),p.get_mpz_t(),B*(2*m+1));
        assert(GMP_NUMB_BITS==64);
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
int main(int argc,char**argv){
    int n=atoi(argv[1]),a=atoi(argv[2]),b=atoi(argv[3]);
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
            if(n<=10)cout<<"pair "<<k<<" "<<l<<" "<<pair<<"\n";
        }
        cout<<"row "<<k<<" "<<nz<<" "<<mid[n]<<" "<<sum<<endl;
        left.swap(mid);mid.swap(right);lastE.swap(nextE);
    }
}
"""

def parts(n, cap):
    if n == 0:
        yield ()
    for i in range(min(n, cap), 0, -1):
        for rest in parts(n-i, i):
            yield (i,) + rest

def direct_one(n, k):
    term = total = comb(2*n-1, n-k)
    for m in range(n, k, -1):
        term, r = divmod(term*m*m*(m-k)*(m+k-1), (n-m+1)*(2*m-1)*(2*m-2))
        assert not r
        total = term-total
    return total

def run(exe, n, a, b):
    t = time.monotonic()
    text = subprocess.check_output([exe, *map(str,(n,a,b))], text=True)
    if n <= 10:
        ones, pairs = Counter(), Counter()
        for lam in parts(n,n):
            h = 1
            for i,r in enumerate(lam):
                for j in range(r):
                    h *= r-j+sum(s>j for s in lam[i+1:])
            wt = (factorial(n)//h)**2
            sites = [r-i for i,r in enumerate(lam) if r-i>=1]
            for k in sites:
                ones[k] += wt
                for l in sites:
                    if l>k: pairs[k,l] += wt
        for line in text.splitlines():
            tag,*vs = line.split()
            k,l,c = map(int,vs[:3])
            if tag == "pair": assert c == pairs[k,l], (n,k,l)
            else: assert c == ones[k] and int(vs[3]) == sum(pairs[k,y] for y in range(k+1,n+1))
        return
    u = {k:direct_one(n,k) for k in range(a-1,b+2)}
    margins, errors, bad = [], [], []
    nz = 0
    for line in text.splitlines():
        tag,*vs = line.split()
        k,z,c,s = map(int,vs)
        assert tag=="row" and k==a+len(margins) and c==u[k] and s>=0
        lo = max(0,c-s)
        gap = lo*lo-u[k-1]*u[k+1]
        margins.append((Fraction(gap,c*c),k))
        errors.append((Fraction(s,c),k))
        nz += z
        if gap<=0: bad.append(k)
    assert len(margins)==b-a+1
    def show(item):
        v,k = item
        return (k, 10**24*v.numerator//v.denominator)
    print("n, inclusive band, tested, nonzero pairs:", n,(a,b),len(margins),nz)
    print("uncertified:",bad,"minimum bound-gap/U^2 (k, floor times 10^24):",show(min(margins)))
    print("max sum(pair)/U:",show(max(errors)),"first and last bound margins:",show(margins[0]),show(margins[-1]))
    print("strict decreases, margin and correction:",*[sum(z[i][0]>z[i+1][0] for i in range(len(z)-1)) for z in (margins, errors)],"of",b-a)
    print("seconds:",round(time.monotonic()-t,2),flush=True)

with TemporaryDirectory(prefix="chen_") as tmp:
    path=Path(tmp)
    (path/"pairs.cpp").write_text(source)
    exe=str(path/"pairs")
    subprocess.run(["g++","-O3","-std=c++17",str(path/"pairs.cpp"),"-lgmpxx","-lgmp","-o",exe],check=True)
    for n in range(4,11): run(exe,n,2,n-1)
    print("All emitted two-site and one-site counts agree with exact hook sums at n=4..10.", flush=True)
    run(exe,1024,64,124)
    run(exe,2048,91,127)
```
