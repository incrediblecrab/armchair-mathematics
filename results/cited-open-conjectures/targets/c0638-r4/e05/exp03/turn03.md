```python
from pathlib import Path
from math import comb, factorial
from fractions import Fraction
from itertools import permutations
from bisect import bisect_left
import subprocess, tempfile, time, json

work = Path.cwd() / "charlier_exact_experiment"
work.mkdir(exist_ok=True)
src = r'''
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
    Z x; int l=std::min(len,(int)a.size()); if(!l)return x;
    mp_ptr q=mpz_limbs_write(x.get_mpz_t(),(long)stride*l);
    memset(q,0,sizeof(mp_limb_t)*stride*l);
    for(int i=0;i<l;i++){
        auto z=a[i].get_mpz_t(); auto sz=mpz_size(z);
        if(sz)memcpy(q+(long)i*stride,mpz_limbs_read(z),sz*sizeof(mp_limb_t));
    }
    mpz_limbs_finish(x.get_mpz_t(),(long)stride*l);return x;
}
V mul(const V&a,const V&b,int len){
    if(std::min({len,(int)a.size(),(int)b.size()})<=8){
        V c(len);
        for(int i=0;i<std::min(len,(int)a.size());i++)
            for(int j=0;j<std::min(len-i,(int)b.size());j++)
                mpz_addmul(c[i+j].get_mpz_t(),a[i].get_mpz_t(),b[j].get_mpz_t());
        for(auto&z:c)z=red(std::move(z));return c;
    }
    int stride=(2*B+32+GMP_NUMB_BITS-1)/GMP_NUMB_BITS,bl=B/GMP_NUMB_BITS;
    Z x=pack(a,len,stride),y;
    if(&a==&b)mpz_mul(x.get_mpz_t(),x.get_mpz_t(),x.get_mpz_t());
    else {y=pack(b,len,stride);mpz_mul(x.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());}
    V c(len);long sz=mpz_size(x.get_mpz_t());auto limbs=mpz_limbs_read(x.get_mpz_t());
    for(int i=0;i<len&&(long)i*stride<sz;i++){
        int nb=std::min<long>(bl,sz-(long)i*stride);
        auto dst=mpz_limbs_write(c[i].get_mpz_t(),nb);
        memcpy(dst,limbs+(long)i*stride,nb*sizeof(mp_limb_t));
        mpz_limbs_finish(c[i].get_mpz_t(),nb);
    }
    return c;
}
V inverse(const V&a,int len){
    if(len==1)return V{Z(1)};
    int h=(len+1)/2;
    V g=inverse(a,h),e=mul(a,g,len);
    for(int i=0;i<h;i++)assert(e[i]==(i==0));
    V tail(e.begin()+h,e.end()),u=mul(g,tail,len-h);
    for(auto&z:u)g.push_back(red(-z));return g;
}
int main(){
    int N,K,count;std::cin>>N>>K>>count;
    std::vector<std::pair<int,int>> query(count);
    for(auto&q:query)std::cin>>q.first>>q.second;
    int L=N+K+2;Z fac;mpz_fac_ui(fac.get_mpz_t(),N);
    int target=mpz_sizeinbase(fac.get_mpz_t(),2);
    B=((target+2*K+64+GMP_NUMB_BITS-1)/GMP_NUMB_BITS)*GMP_NUMB_BITS;
    Z mod=Z(1)<<B;
    V odd(L),a{Z(1)},b(L);odd[0]=1;
    for(int i=1;i<L;i++)odd[i]=red(odd[i-1]*(i>>__builtin_ctz((unsigned)i)));
    Z inv;assert(mpz_invert(inv.get_mpz_t(),odd.back().get_mpz_t(),mod.get_mpz_t()));
    for(int i=L-1;i>=0;i--){
        b[i]=red((inv*inv)<<(2*__builtin_popcount((unsigned)i)));
        if(i)inv=red(inv*(i>>__builtin_ctz((unsigned)i)));
    }
    for(int j=1;j<=K;j++){
        for(auto [n,k]:query)if(k==j){
            int s=2*__builtin_popcount((unsigned)n);
            Z z=red(b[n]*odd[n]*odd[n]);
            assert(mpz_divisible_2exp_p(z.get_mpz_t(),s));
            z>>=s;mpz_fdiv_r_2exp(z.get_mpz_t(),z.get_mpz_t(),target);
            std::cout<<n<<" "<<k<<" "<<z.get_str(16)<<"\n";
        }
        if(j==K)break;
        int l=b.size();V d(l),dd(l);
        for(int i=0;i<l;i++){d[i]=red(b[i]*i);dd[i]=red(d[i]*i);}
        V num=mul(b,dd,l),neg=mul(d,d,l);
        for(int i=1;i<l;i++){
            Z z=red(num[i]-neg[i]);assert(mpz_divisible_2exp_p(z.get_mpz_t(),2));
            num[i-1]=z>>2;
        }
        num.resize(l-1);V c=(a.size()==1)?std::move(num):mul(num,inverse(a,l-1),l-1);
        // Only B-2*j bits are guaranteed after the divisions by 4.
        Z err=c[0]-1;assert(mpz_divisible_2exp_p(err.get_mpz_t(),B-2*j));
        c[0]=1;
        a=std::move(b);b=std::move(c);
    }
}
'''
(work/"toda3.cpp").write_text(src)
subprocess.run(["g++","-O3","-std=c++17",str(work/"toda3.cpp"),"-lgmpxx","-lgmp","-o",str(work/"toda3")],check=True)
driver = r'''
from pathlib import Path
from fractions import Fraction
from math import comb,factorial
import subprocess,time,json
work=Path(__file__).resolve().parent
def selection(n):
    events=[];a,b=1,n-1
    for r in range(2,n):
        a,b=b,(n-r)*b-(r-1)*a;k=n-r
        if not b: events.append((k-1,k,k+1))
        elif a and (a<0)!=(b<0): events.append((k,k+1))
        if len(events)==2: break
    return sorted(set().union(*events))
def occupation(n,k):
    term=factorial(n-k)*comb(n,k)**2;total=term
    for q in range(k,n):
        term,rem=divmod(-term*(n-q)*(2*q)*(2*q+1),(q+1)**2*(q-k+1)*(q+k))
        assert not rem
        total+=term
    return total
def run(rows,tag):
    need=sorted({(n,j) for n,ks in rows.items() for k in ks for j in range(k-2,k+2)})
    start=time.monotonic()
    inp=f"{max(rows)} {max(j for n,j in need)} {len(need)}\n"+''.join(f"{n} {j}\n" for n,j in need)
    p=subprocess.run([str(work/"toda3")],input=inp,text=True,capture_output=True)
    if p.returncode:raise RuntimeError(p.stderr)
    C={(int(n),int(j)):int(h,16) for n,j,h in (s.split() for s in p.stdout.splitlines())}
    assert sorted(C)==need
    (work/(tag+".hex")).write_text(p.stdout)
    out=[]
    for n,ks in rows.items():
        P={j:C[n,j]-C[n,j-1] for k in ks for j in (k-1,k,k+1)}
        A={j:occupation(n,j) for j in P}
        assert all(0<P[j]<=A[j]<=factorial(n) for j in P)
        for k in ks:
            T=Fraction(P[k]**2,P[k-1]*P[k+1]);U=Fraction(A[k]**2,A[k-1]*A[k+1])
            out.append((n,k,*[(x-1)*10**24//1 for x in (U,T/U,T)]))
    (work/(tag+".json")).write_text(json.dumps(out))
    print(tag,"seconds",round(time.monotonic()-start,2),"cases",len(out),"dips",sum(r[2]<0 for r in out),
          "R(v)>1",sum(r[3]>0 for r in out),"R(P)>1",sum(r[4]>0 for r in out),flush=True)
    print("extremizers: min R(A), min R(v), min R(P), max R(P)",
          [f(out,key=lambda r:r[i]) for f,i in [(min,2),(min,3),(min,4),(max,4)]],flush=True)
    print("quartic minimizers:",[r for r in out if (r[0],r[1]) in [(625,42),(1296,58),(2401,88),(4096,117)]],flush=True)
    return C
sizes=sorted({m*m for m in range(23,41)}|{m*m+d for m in range(23,33) for d in (-1,1)}|{m**4 for m in range(5,9)})
'''
(work/"driver3.py").write_text(driver)
import sys
sys.path.insert(0,str(work))
from driver3 import run,selection,sizes
C=run({n:list(range(3,n)) for n in range(4,9)},"sanity3")
for n in range(4,9):
    t=[0]*(n+1)
    for w in permutations(range(n)):
        a=[]
        for x in w:
            i=bisect_left(a,x)
            if i==len(a):a.append(x)
            else:a[i]=x
        t[len(a)]+=1
    assert all(v==sum(t[:k+1]) for (m,k),v in C.items() if m==n)
print("independent LIS enumeration matched",flush=True)
start=time.monotonic()
run({n:selection(n) for n in sizes if n<=530},"strongest3")
print("proceeding to 1025",flush=True)
run({n:selection(n) for n in sizes if 530<n<=1025},"middle3")
```
