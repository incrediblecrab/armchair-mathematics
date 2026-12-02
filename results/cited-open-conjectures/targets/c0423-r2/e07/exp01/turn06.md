```python
from decimal import Decimal, localcontext
from math import gcd, isqrt, prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from sympy import divisors, factorint, primitive_root

A = 5963006512550718759164254884728104465982384642510986707859139761391
M = 14187784967830709134353003053873250674066548007363693446520024201160
with localcontext() as ctx:
    ctx.prec = 920
    e = Decimal(2000).exp()
    lo = int(e.next_minus())
    assert lo == int(e.next_plus())
p = lo + 1 + (A-lo-1) % M + 24*M
w = 930
m = 2*p - 25*w*w
F = 2*89*929
R, rem = divmod(m, F)
assert rem == 0 and R % 8 == 5 and gcd(F, R) == 1

# Prove the large cofactor at the small witness, rather than treating a PRP
# as a prime in the divisor sum. R == 1 mod 4 permits a quadratic anchor.
T = 4324320
Q = sorted(int(d)+1 for d in divisors(T) if d%2==0 and
           all((d+1)%j for j in range(2, isqrt(d+1)+1)))
S = prod(Q)
while (S//Q[-1])**2 > R:
    S //= Q.pop()
assert gcd(R,S*T)==1 and S*S>R
jobs = set()
gens = {}
for q in Q:
    gens[q] = int(primitive_root(q))
    for ell,k in factorint(q-1).items():
        assert pow(gens[q],(q-1)//int(ell),q) != 1
        jobs.add((q,gens[q],int(ell),int(ell**k)))

# For a prime divisor r of R, the order-ell anchor forces
# v_ell(r^h-1) >= v_ell(R^h-1), h=ell-1. Indeed tau^(R^h-1)
# has order ell, whereas tau^(r^h-1) has order at most ell.
# Thus r^h is in the ell-adic closure of <R^h>, also for ell=2
# since R == 1 mod 4. Higher character orders synchronize via this closure.
anchors = []
for ell in map(int,factorint(T)):
    h = ell-1
    q = next(q for q in Q if (q-1)%ell==0 and pow(R,(q-1)//ell,q)!=1)
    jobs.add((q,gens[q],ell,ell))
    v = 1
    while pow(R,h,ell**(v+1))==1:
        v += 1
    anchors.append((ell,q,v))
jobs = sorted(jobs)
print("R bits, S bits, count of q, Jacobi identities:", R.bit_length(), S.bit_length(), len(Q), len(jobs))
print("R anchors (ell,q,v_ell(R^(ell-1)-1)):", anchors, flush=True)

src = r'''
#include <gmpxx.h>
#include <algorithm>
#include <cstring>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Z=mpz_class;
using P=vector<Z>;
Z N;
int q,g,l,m,h,d,blk;
vector<int> logs;
map<int,P> memo;
P one(){P a(d);a[0]=1;return a;}
void reduce(P& a){
    for(int i=m-1;i>=d;--i) for(int b=1;b<l;++b) a[i-b*h]-=a[i];
    a.resize(d);
    for(auto& x:a) mpz_mod(x.get_mpz_t(),x.get_mpz_t(),N.get_mpz_t());
}
P mon(int j){P a(m);a[j%m]=1;reduce(a);return a;}
void pack(Z& z,const P& a){
    auto w=mpz_limbs_write(z.get_mpz_t(),blk*d);
    memset(w,0,sizeof(*w)*blk*d);
    for(int i=0;i<d;++i) {
        size_t n=mpz_size(a[i].get_mpz_t());
        if(n) memcpy(w+i*blk,mpz_limbs_read(a[i].get_mpz_t()),n*sizeof(*w));
    }
    mpz_limbs_finish(z.get_mpz_t(),blk*d);
}
P mul(const P& a,const P& b){
    if(d==1){P c(1);c[0]=(a[0]*b[0])%N;return c;}
    Z x,y,z;
    pack(x,a);
    if(&a==&b) mpz_mul(z.get_mpz_t(),x.get_mpz_t(),x.get_mpz_t());
    else {pack(y,b);mpz_mul(z.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());}
    P c(m);Z v;
    int n=mpz_size(z.get_mpz_t());
    auto u=mpz_limbs_read(z.get_mpz_t());
    for(int i=0;i<=2*d-2 && i*blk<n;++i){
        mpz_import(v.get_mpz_t(),min(blk,n-i*blk),-1,sizeof(mp_limb_t),0,0,u+i*blk);
        c[i%m]+=v;
    }
    reduce(c);return c;
}
P power(const P& a,const Z& e){
    if(d==1){P c(1);mpz_powm(c[0].get_mpz_t(),a[0].get_mpz_t(),e.get_mpz_t(),N.get_mpz_t());return c;}
    vector<P> tab(16);tab[0]=one();tab[1]=a;
    for(int i=2;i<16;++i) tab[i]=mul(tab[i-1],a);
    string s=e.get_str(16);
    P v=tab[stoi(s.substr(0,1),nullptr,16)];
    for(size_t i=1;i<s.size();++i){
        for(int j=0;j<4;++j) v=mul(v,v);
        int k=s[i]>'9'?s[i]-'a'+10:s[i]-'0';
        if(k)v=mul(v,tab[k]);
    }
    return v;
}
P H(int a){
    if(memo.count(a))return memo[a];
    if(a==1)return memo[a]=one();
    int b=a/2,c=a-b;
    P J(m);
    if(a==m)J[(b*(long long)logs[q-1])%m]=q;
    else {
        vector<int> counts(m);
        for(int x=2;x<q;++x)++counts[(b*(long long)logs[x]+c*(long long)logs[q+1-x])%m];
        for(int i=0;i<m;++i)J[i]=counts[i];
    }
    reduce(J);
    P u=H(b),v=H(c);
    return memo[a]=mul(mul(u,v),J);
}
int main(){
    static_assert(GMP_NAIL_BITS==0);
    int J,prev=0;
    cin>>N>>J;
    for(int i=1;i<=J;++i){
        cin>>q>>g>>l>>m;
        if(prev!=q){
            logs.assign(q,-1);int x=1;
            for(int j=0;j<q-1;++j){
                if(logs[x]!=-1)return 2;
                logs[x]=j;x=(long long)x*g%q;
            }
            if(x!=1)return 3;
            prev=q;
        }
        h=m/l;d=m-h;
        blk=(2*mpz_sizeinbase(N.get_mpz_t(),2)+8+GMP_NUMB_BITS-1)/GMP_NUMB_BITS;
        int s=mpz_fdiv_ui(N.get_mpz_t(),m),idx=logs[mpz_fdiv_ui(N.get_mpz_t(),q)];
        int want=(m-((long long)s*idx)%m)%m;
        memo.clear();
        if(mul(power(H(m),(N-s)/m),H(s))!=mon(want)){
            cout<<"failed (q,l,m) "<<q<<" "<<l<<" "<<m<<endl;return 4;
        }
    }
    Z S;unsigned long T;
    cin>>S>>T;
    Z v=1,n=N%S,root;
    mpz_sqrt(root.get_mpz_t(),N.get_mpz_t());
    unsigned long ord=0,checked=0;
    do{
        if(v>1 && v<=root){
            ++checked;
            if(mpz_divisible_p(N.get_mpz_t(),v.get_mpz_t()))return 5;
        }
        v=(v*n)%S;++ord;
        if(ord>T)return 6;
    }while(v!=1);
    cout<<"R: identities passed, ord_S(R), residues tested for divisibility, factors found: "
        <<J<<" "<<ord<<" "<<checked<<" 0"<<endl;
}
'''
with TemporaryDirectory() as tmp:
    path = Path(tmp)/"verify.cpp"
    exe = Path(tmp)/"verify"
    path.write_text(src)
    run(["g++","-std=c++17","-O3",str(path),"-lgmpxx","-lgmp","-o",str(exe)],check=True)
    data = f"{R} {len(jobs)}\n" + "".join("%d %d %d %d\n"%j for j in jobs) + f"{S} {T}\n"
    run([str(exe)],input=data,text=True,check=True)

assert 89%4==929%4==R%4==1
assert all(all(q%j for j in range(2,isqrt(q)+1)) for q in (89,929))
D930 = (1+0)*(1+1)**3
print("w=930 exact divisor sum, contribution for both signs:", D930, 8*D930)

# Independently reconstruct a polynomial witness without using primality.
def corn(n):
    if n==2:
        return 1,1,0
    for a in range(2,256):
        b=pow(a,(n-1)//4,n)
        if b*b%n != n-1:
            continue
        x,y=n,min(b,n-b)
        while y*y>n:
            x,y=y,x%y
        z=isqrt(n-y*y)
        if y*y+z*z==n:
            return y,z,a
    raise ArithmeticError("no Cornacchia witness")
u,v=1,0
bases=[]
for q in (R,2,89,929):
    c,d,a=corn(q)
    bases.append(a)
    u,v=u*c-v*d,u*d+v*c
assert u*u+v*v+25*w*w==2*p
if u%2==0:
    u,v=v,u
if u%5!=1: u=-u
if v%5!=1: v=-v
x,y,z=(u-1)//10,(v+5*w-1)//10,(v-5*w-1)//10
assert x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2==(p-1)//10
print("Cornacchia bases for factors (R,2,89,929):",bases,"; P identity exact")
```
