```python
from pathlib import Path
from tempfile import TemporaryDirectory
from math import comb, factorial
from fractions import Fraction
import subprocess, time

source = r'''
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <cstring>
#include <iostream>
#include <vector>
using Z=mpz_class; using V=std::vector<Z>;
int B;
Z red(Z x){mpz_fdiv_r_2exp(x.get_mpz_t(),x.get_mpz_t(),B);return x;}
Z pack(const V&a,int len,int stride){
 Z x;int l=std::min(len,(int)a.size());if(!l)return x;
 long lim=(long)stride*l;auto q=mpz_limbs_write(x.get_mpz_t(),lim);memset(q,0,sizeof(*q)*lim);
 for(int i=0;i<l;i++){auto z=a[i].get_mpz_t();auto sz=mpz_size(z);
   if(sz)memcpy(q+(long)i*stride,mpz_limbs_read(z),sz*sizeof(*q));}
 mpz_limbs_finish(x.get_mpz_t(),lim);return x;
}
V mul(const V&a,const V&b,int len){
 V c(len);
 if(std::min({len,(int)a.size(),(int)b.size()})<=8){
   for(int i=0;i<std::min(len,(int)a.size());i++)
     for(int j=0;j<std::min(len-i,(int)b.size());j++)
       mpz_addmul(c[i+j].get_mpz_t(),a[i].get_mpz_t(),b[j].get_mpz_t());
   for(auto&z:c)z=red(std::move(z));return c;
 }
 int stride=(2*B+32+GMP_NUMB_BITS-1)/GMP_NUMB_BITS,bl=B/GMP_NUMB_BITS;
 Z x=pack(a,len,stride);
 if(&a==&b)mpz_mul(x.get_mpz_t(),x.get_mpz_t(),x.get_mpz_t());
 else {Z y=pack(b,len,stride);mpz_mul(x.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());}
 long sz=mpz_size(x.get_mpz_t());auto limbs=mpz_limbs_read(x.get_mpz_t());
 for(int i=0;i<len&&(long)i*stride<sz;i++){
   int nb=std::min<long>(bl,sz-(long)i*stride);auto dst=mpz_limbs_write(c[i].get_mpz_t(),nb);
   memcpy(dst,limbs+(long)i*stride,nb*sizeof(*dst));mpz_limbs_finish(c[i].get_mpz_t(),nb);}
 return c;
}
V inverse(const V&a,int len){
 if(len==1)return V{Z(1)};
 int h=(len+1)/2;V g=inverse(a,h),e=mul(a,g,len);
 for(int i=0;i<h;i++)assert(e[i]==(i==0));
 V tail(e.begin()+h,e.end()),u=mul(g,tail,len-h);
 for(auto&z:u)g.push_back(red(-z));return g;
}
int main(){
 int N,K,count;std::cin>>N>>K>>count;
 std::vector<std::pair<int,int>> query(count);for(auto&q:query)std::cin>>q.first>>q.second;
 int L=N+K+2;Z fac;mpz_fac_ui(fac.get_mpz_t(),N);
 int target=mpz_sizeinbase(fac.get_mpz_t(),2);
 B=((target+2*K+64+GMP_NUMB_BITS-1)/GMP_NUMB_BITS)*GMP_NUMB_BITS;
 Z mod=Z(1)<<B;V odd(L),a{Z(1)},b(L);odd[0]=1;
 for(int i=1;i<L;i++)odd[i]=red(odd[i-1]*(i>>__builtin_ctz((unsigned)i)));
 Z inv;assert(mpz_invert(inv.get_mpz_t(),odd.back().get_mpz_t(),mod.get_mpz_t()));
 for(int i=L-1;i>=0;i--){
   b[i]=red((inv*inv)<<(2*__builtin_popcount((unsigned)i)));
   if(i)inv=red(inv*(i>>__builtin_ctz((unsigned)i)));
 }
 for(int j=1;j<=K;j++){
   for(auto [n,k]:query)if(k==j){
     int s=2*__builtin_popcount((unsigned)n);Z z=red(b[n]*odd[n]*odd[n]);
     assert(mpz_divisible_2exp_p(z.get_mpz_t(),s));z>>=s;
     mpz_fdiv_r_2exp(z.get_mpz_t(),z.get_mpz_t(),target);
     std::cout<<n<<" "<<k<<" "<<z.get_str(16)<<"\n";
   }
   if(j==K)break;
   int l=b.size();V d(l),dd(l);
   for(int i=0;i<l;i++){d[i]=red(b[i]*i);dd[i]=red(d[i]*i);}
   V num=mul(b,dd,l),neg=mul(d,d,l);
   for(int i=1;i<l;i++){Z z=red(num[i]-neg[i]);assert(mpz_divisible_2exp_p(z.get_mpz_t(),2));num[i-1]=z>>2;}
   num.resize(l-1);V c=(a.size()==1)?std::move(num):mul(num,inverse(a,l-1),l-1);
   Z e=c[0]-1;assert(mpz_divisible_2exp_p(e.get_mpz_t(),B-2*j));c[0]=1;
   a=std::move(b);b=std::move(c);
 }
}
'''
def occupation(n,k):
    t=factorial(n-k)*comb(n,k)**2
    a=t
    for q in range(k,n):
        t,rem=divmod(-t*(n-q)*(2*q)*(2*q+1),(q+1)**2*(q-k+1)*(q+k))
        assert not rem
        a+=t
    return a

n=2401
ks=(82,83,88,89)
js=sorted({j for k in ks for j in range(k-2,k+2)})
inp=f"{n} {max(js)} {len(js)}\n"+''.join(f"{n} {j}\n" for j in js)
with TemporaryDirectory() as td:
    path=Path(td)
    (path/"t.cpp").write_text(source)
    subprocess.run(["g++","-O3","-std=c++17",str(path/"t.cpp"),"-lgmpxx","-lgmp","-o",str(path/"t")],check=True)
    start=time.monotonic()
    p=subprocess.run([str(path/"t")],input=inp,text=True,capture_output=True,check=True)
    print("Gessel reconstruction at 2401, seconds",round(time.monotonic()-start,2),flush=True)
C={int(k):int(h,16) for _,k,h in (s.split() for s in p.stdout.splitlines())}
assert sorted(C)==js
F=factorial(n)
P={j:C[j]-C[j-1] for k in ks for j in (k-1,k,k+1)}
A={j:occupation(n,j) for j in P}
assert all(0<P[j]<=A[j]<=F for j in P)
print("n,k, floor(10^24 times (R(A)-1,R(v)-1,R(P)-1)), sign D")
for k in ks:
    U=Fraction(A[k]**2,A[k-1]*A[k+1]);T=Fraction(P[k]**2,P[k-1]*P[k+1])
    D=P[k]**2-P[k-1]*P[k+1]
    print(n,k,*((x-1)*10**24//1 for x in (U,T/U,T)),(D>0)-(D<0))
```
