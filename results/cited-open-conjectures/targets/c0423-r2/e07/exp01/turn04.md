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
N = lo + 1 + (A-lo-1) % M + 24*M
T = 4324320
Q = sorted(int(d)+1 for d in divisors(T) if d%2 == 0 and
           all((d+1)%j for j in range(2, isqrt(d+1)+1)))
S = prod(Q)
while (S//Q[-1])**2 > N:
    S //= Q.pop()
assert S*S > N and gcd(N,S*T) == 1
jobs = []
for q in Q:
    g = int(primitive_root(q))
    assert all(pow(g,(q-1)//int(l),q) != 1 for l in factorint(q-1))
    jobs.extend((q,g,int(l),int(l**k)) for l,k in factorint(q-1).items())
assert 17 in Q and N%4 == 3 and pow(17,(N-1)//2,N) == N-1
jobs.append((17,int(primitive_root(17)),2,4))
for l,q in [(3,7),(5,11),(7,29),(11,23),(13,79)]:
    assert q in Q and (q-1)%l == 0 and (q-1)%(l*l) != 0
    assert pow(N%q,(q-1)//l,q) != 1
assert pow(N%17,8,17) == 16
jobs.sort()
print("N proof: T, number of q, largest q, S bits, Jacobi tests =",
      T,len(Q),Q[-1],S.bit_length(),len(jobs),flush=True)

# For each m=l^k || q-1, tau=sum chi(x) zeta_q^x:
# test tau^N / tau(chi^N) = chi(N)^(-N) in the cyclotomic ring mod N.
# Jacobi sums put the entire quotient in the much smaller ring Z[zeta_m]/N.
cpp = r'''
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstdlib>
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
P one(){ P x(d); x[0]=1; return x; }
void reduce(P& x){
    for(int j=m-1;j>=d;--j) for(int b=1;b<l;++b) x[j-b*h]-=x[j];
    x.resize(d);
    for(auto& a:x) mpz_mod(a.get_mpz_t(),a.get_mpz_t(),N.get_mpz_t());
}
P mon(int k){
    P a(m); a[k%m]=1; reduce(a); return a;
}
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
    if(d==1){ P c(1); c[0]=(a[0]*b[0])%N; return c; }
    Z x,y,z;
    pack(x,a);
    if(&a==&b) mpz_mul(z.get_mpz_t(),x.get_mpz_t(),x.get_mpz_t());
    else {pack(y,b); mpz_mul(z.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());}
    P c(m); Z v;
    int n=mpz_size(z.get_mpz_t());
    auto u=mpz_limbs_read(z.get_mpz_t());
    for(int i=0;i<=2*d-2 && i*blk<n;++i){
        mpz_import(v.get_mpz_t(),min(blk,n-i*blk),-1,sizeof(mp_limb_t),0,0,u+i*blk);
        c[i%m]+=v;
    }
    reduce(c); return c;
}
P power(const P& a,const Z& e){
    if(d==1){ P c(1); mpz_powm(c[0].get_mpz_t(),a[0].get_mpz_t(),e.get_mpz_t(),N.get_mpz_t()); return c;}
    vector<P> table(16);
    table[0]=one(); table[1]=a;
    for(int i=2;i<16;++i) table[i]=mul(table[i-1],a);
    string s=e.get_str(16);
    P v=table[stoi(s.substr(0,1),nullptr,16)];
    for(size_t i=1;i<s.size();++i){
        for(int j=0;j<4;++j) v=mul(v,v);
        int k=s[i]>'9'?s[i]-'a'+10:s[i]-'0';
        if(k) v=mul(v,table[k]);
    }
    return v;
}
// H(a)=tau^a/tau(chi^a) for a<m, and H(m)=tau^m.
P H(int a){
    auto it=memo.find(a);
    if(it!=memo.end()) return it->second;
    if(a==1) return memo[a]=one();
    int b=a/2,c=a-b;
    P J(m);
    if(a==m) J[(b*(long long)logs[q-1])%m]=q;
    else {
        vector<int> counts(m);
        for(int x=2;x<q;++x)
            ++counts[(b*(long long)logs[x]+c*(long long)logs[q+1-x])%m];
        for(int i=0;i<m;++i) J[i]=counts[i];
    }
    reduce(J);
    P u=H(b),v=H(c);
    return memo[a]=mul(mul(u,v),J);
}
int main(){
    static_assert(GMP_NAIL_BITS==0);
    int J,prev=0;
    cin>>N>>J;
    auto start=chrono::steady_clock::now();
    for(int i=1;i<=J;++i){
        cin>>q>>g>>l>>m;
        if(prev!=q){
            logs.assign(q,-1);
            int x=1;
            for(int j=0;j<q-1;++j){
                if(logs[x]!=-1) return 2;
                logs[x]=j; x=(long long)x*g%q;
            }
            if(x!=1) return 3;
            prev=q;
        }
        h=m/l; d=m-h;
        blk=(2*mpz_sizeinbase(N.get_mpz_t(),2)+8+GMP_NUMB_BITS-1)/GMP_NUMB_BITS;
        int s=mpz_fdiv_ui(N.get_mpz_t(),m);
        int idx=logs[mpz_fdiv_ui(N.get_mpz_t(),q)];
        int want=(m-((long long)s*idx)%m)%m;
        memo.clear();
        P actual=mul(power(H(m),(N-s)/m),H(s));
        if(actual!=mon(want)){
            cout<<"FAIL q,l,m "<<q<<" "<<l<<" "<<m<<endl; return 4;
        }
        if(i%80==0 || i==J)
            cout<<"Jacobi identities passed "<<i<<"/"<<J<<"; last q "<<q<<"; seconds "
                <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
    Z S; unsigned long T;
    cin>>S>>T;
    Z v=1,n=N%S,root;
    mpz_sqrt(root.get_mpz_t(),N.get_mpz_t());
    unsigned long ord=0,checked=0;
    do{
        if(v>1 && v<=root){
            ++checked;
            if(mpz_divisible_p(N.get_mpz_t(),v.get_mpz_t())){
                cout<<"factor "<<v<<endl;return 5;
            }
        }
        v=(v*n)%S; ++ord;
        if(ord>T) return 6;
    }while(v!=1);
    cout<<"ord_S(N), residues in [2,sqrt(N)] tested, divisors found: "
        <<ord<<" "<<checked<<" 0"<<endl;
}
'''
with TemporaryDirectory() as tmp:
    src = Path(tmp)/"jacobi.cpp"
    exe = Path(tmp)/"jacobi"
    src.write_text(cpp)
    run(["g++","-std=c++17","-O3",str(src),"-lgmpxx","-lgmp","-o",str(exe)],check=True)
    data = f"{N} {len(jobs)}\n" + "".join("%d %d %d %d\n"%j for j in jobs) + f"{S} {T}\n"
    run([str(exe)],input=data,text=True,check=True)
```
