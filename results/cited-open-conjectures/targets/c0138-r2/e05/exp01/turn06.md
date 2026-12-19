```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, TimeoutExpired
from math import gcd, prod
from fractions import Fraction
from sympy import factorint

# Complement to rad(U)<=500 at c<=10^36. Write rt=rad(p), ra=rad(D).
# If rad(U)>500 and N<=10^6, then rt*ra<=floor(10^6/501).
# Include rad(U)>=327 in this strip so Reyssat is an independent positive control.
src = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Z=__uint128_t;
using I=uint64_t;
constexpr int C=1000000, L=C/501, LO=327;
const Z H=Z(1000000000000000000ULL)*1000000000000000000ULL;
int rad[C+1], bucket[1<<18];
vector<int> primes;
vector<Z> bases[L+1], defects[L/2+1];
struct Hash{
    size_t operator()(Z x)const{
        I z=I(x)^(I(x>>64)*0x9e3779b97f4a7c15ULL);
        z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
        return z^(z>>27);
    }
};
unordered_map<Z,int,Hash> primepowers;
struct Trial{int l; Z inv, threshold;};
vector<Trial> divisors;
I pair_count=0, orientation_count=0, radical_pass=0;

string dec(Z x){
    if(!x)return "0";
    string s;
    while(x){s.push_back('0'+int(x%10)); x/=10;}
    reverse(s.begin(),s.end());return s;
}
int bits(Z u){
    I h=u>>64;
    return h ? 128-__builtin_clzll(h) : 64-__builtin_clzll(I(u));
}
void multiples(const vector<int>& F,size_t i,Z n,Z cap,vector<Z>& out){
    if(i==F.size()){out.push_back(n);return;}
    int l=F[i];
    while(n<=cap/l){n*=l;multiples(F,i+1,n,cap,out);}
}
int bounded_rad(Z n,int B,const vector<Trial>& trial){
    int acc=1;
    if(!(n&1)){
        acc=2; B/=2;
        do{n>>=1;}while(!(n&1));
    }
    for(const auto& t:trial){
        if(n<=C || t.l*t.l>B) break;
        // For odd l, n*inv(l) mod 2^128 equals n/l iff it is <= floor((2^128-1)/l).
        Z y=n*t.inv;
        if(y>t.threshold) continue;
        acc*=t.l; B/=t.l;
        do{n=y; y=n*t.inv;}while(y<=t.threshold);
    }
    int rest;
    if(n<=C) rest=rad[int(n)];
    else{
        // All untested primes exceed sqrt(B), or cannot divide n by coprimality.
        // Thus n must be a power of one prime <=B; n>C rules out exponent one.
        if(bucket[Hash{}(n)&((1<<18)-1)]>B) return 0;
        auto it=primepowers.find(n);
        if(it==primepowers.end()) return 0;
        rest=it->second;
    }
    return rest<=B ? acc*rest : 0;
}
void check(Z T,Z U,Z D,I p,int s,int rt,int ra,int B,const vector<Trial>& tr){
    ++orientation_count;
    int ru=bounded_rad(U,B,tr);
    if(ru<LO) return;
    I N=I(rt)*ra*ru;
    Z b=min(T,U);
    if(b<=1000000000 && b*b<=Z(N)*N*N) return;
    ++radical_pass;
    cout<<"row "<<dec(D)<<" "<<dec(T)<<" "<<dec(U)<<" "<<p<<" "<<s<<" "<<N<<" "<<ru<<"\n";
}
int main(){
    fill(rad+1,rad+C+1,1);
    fill(bucket,bucket+(1<<18),C+1);
    for(int i=2;i<=C;++i) if(rad[i]==1){
        primes.push_back(i);
        for(int j=i;j<=C;j+=i) rad[j]*=i;
        if(i<=C/2){
            for(Z v=i;v<=H/i;){
                v*=i;
                if(v>C){
                    primepowers.emplace(v,i);
                    int &m=bucket[Hash{}(v)&((1<<18)-1)];
                    m=min(m,i);
                }
            }
        }
        if(i>2 && i<=707){
            Z inv=1;
            for(int j=0;j<7;++j) inv*=2-Z(i)*inv;
            divisors.push_back({i,inv,(~Z(0))/i});
        }
    }
    const Z DMAX=(Z(1)<<((2*bits(H)+4)/3))/(2*LO);
    for(int r=1;r<=L;++r) if(rad[r]==r){
        vector<int> F;
        for(int l:primes){if(l>r)break;if(r%l==0)F.push_back(l);}
        if(r>=2) multiples(F,0,1,1000000000,bases[r]);
        if(r<=L/2){
            multiples(F,0,1,DMAX,defects[r]);
            sort(defects[r].begin(),defects[r].end());
        }
    }
    for(int rt=2;rt<=L;++rt){
        if(!bases[rt].empty()) for(int ra=1;rt*ra<=L;++ra){
            if(defects[ra].empty() || gcd(rt,ra)!=1) continue;
            int B=C/(rt*ra);
            vector<Trial> tr;
            for(auto t:divisors){
                if(t.l*t.l>B) break;
                if((rt*ra)%t.l) tr.push_back(t);
            }
            for(Z base:bases[rt]){
                I p=I(base);
                Z T=base*base; T*=T;
                for(int s=4;;++s){
                    // R>=1/3 implies P^3<=3*T^2. K=k*q>=rad(U).
                    // D<b implies U>T/2; K^s=k^(s-1)*U>T, so K>p for k>=2.
                    Z cap=Z(1)<<((2*bits(T)+4)/3);
                    Z dmax=min(T-1,cap/(base*max<I>(p,LO)));
                    for(Z D:defects[ra]){
                        if(D>dmax) break;
                        ++pair_count;
                        if(D<=H-T) check(T,T+D,D,p,s,rt,ra,B,tr);
                        if(2*D<T) check(T,T-D,D,p,s,rt,ra,B,tr);
                    }
                    if(T>H/base) break;
                    T*=base;
                }
            }
        }
        if(rt==2 || rt==6 || rt==30 || rt%100==0)
            cout<<"progress "<<rt<<" "<<pair_count<<" "<<orientation_count<<endl;
    }
    cout<<"done "<<L<<" "<<pair_count<<" "<<orientation_count<<" "<<radical_pass<<endl;
}
'''
with TemporaryDirectory() as td:
    path=Path(td)
    (path/"comp.cpp").write_text(src)
    run(["g++","-std=c++17","-O3",str(path/"comp.cpp"),"-o",str(path/"comp")],check=True)
    try:
        lines=run([str(path/"comp")],capture_output=True,text=True,check=True,timeout=265).stdout.splitlines()
    except TimeoutExpired as exc:
        data=exc.stdout or b""
        lines=(data.decode() if isinstance(data,bytes) else data).splitlines()
        print("Time limit; only the last flushed progress range is certified.")
print("Last progress or completion:", [x for x in lines if x.startswith(("progress","done"))][-1:])
near=[]
for line in lines:
    if not line.startswith("row "): continue
    D,T,U,p,s,N,ru=map(int,line.split()[1:])
    F=factorint(U)
    q=prod(l**(e//s) for l,e in F.items())
    k=U//q**s
    b,c=min(T,U),max(T,U)
    assert p**s==T and D==c-b<b and c<=10**36 and gcd(p,U)==1
    assert ru==prod(F)>=327 and N==prod(factorint(D))*prod(factorint(p))*ru<=10**6
    assert b*b>N**3
    if k==1 or q==1: continue
    P=D*p*k*q
    if 3*b*b>=P**3:
        near.append((D,b,c,s,p,q,k,ru,N,P,Fraction(b*b,P**3)))
print("All R>=1/3 in processed strip (D,b,c,s,p,q,k,rad(U),N,P,R):",near)
print("Complement rad(U)>500:",[x for x in near if x[7]>500])
if lines and lines[-1].startswith("done"):
    assert any(x[3:7]==(5,23,9,109) and x[9]==45126 for x in near)
```
