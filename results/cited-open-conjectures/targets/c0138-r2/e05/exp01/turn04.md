```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from math import gcd, prod
from fractions import Fraction
from sympy import factorint

# Extend the conductor-limited reconstruction to c <= 10^36.
# First branch: rad(U) <= 500. Use the stronger threshold 3*b^2 >= P^3
# so the control is a positive control for the search, not just for the parser.
# At this threshold D^3*p^3 <= 3*T^2, so D < p^(s-1) for T=p^s, p>=2.
# Each neighboring s-th power is at least p^(s-1) away from T.
# Consequently only floor(U^(1/s)) and its successor need testing.
src = r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using Z=__uint128_t;
using I=uint64_t;
const Z H=Z(1000000000000000000ULL)*1000000000000000000ULL;
constexpr int J=500;
vector<Z> powers[122], primepow[J+1];
vector<int> f;
array<int,8> e;
I nU=0, nDegrees=0, nCandidates=0;

string dec(Z x){
    if(!x) return "0";
    string s;
    while(x){s.push_back('0'+int(x%10)); x/=10;}
    reverse(s.begin(),s.end());return s;
}
int bits(Z u){
    I hi=u>>64;
    return hi ? 128-__builtin_clzll(hi) : 64-__builtin_clzll(I(u));
}
Z power(I p,int s){
    if(s>=6) return p<powers[s].size() ? powers[s][p] : H+1;
    Z w=Z(p)*p; w*=w;
    return s==4 ? w : w*p;
}
void test(int r,Z U){
    ++nU;
    int m=*max_element(e.begin(),e.begin()+f.size());
    if(m<4) return;
    double logU=log(double(U));
    Z cap=Z(1)<<((2*bits(U)+4)/3); // P^3 <= 3 U^2 implies P < cap.
    for(int s=4;s<=m;++s){
        Z K=1; // k*q at maximal q
        bool integral=true;
        for(size_t i=0;i<f.size();++i){
            int rem=e[i]%s;
            if(rem) integral=false;
            K*=primepow[f[i]][rem+e[i]/s];
        }
        if(integral || K>cap/2) continue;
        ++nDegrees;
        I hi=s==4 ? 1000000000ULL : s==5 ? 16000000ULL : powers[s].size()-1;
        I t=min(hi,I(exp(logU/s)));
        while(t && power(t,s)>U) --t;
        while(t<hi && power(t+1,s)<=U) ++t;
        for(I p=t;p<=t+1;++p){
            if(p<2 || gcd(p,I(r))!=1) continue;
            Z T=power(p,s);
            if(T>H || U==T) continue;
            Z D=T>U ? T-U : U-T;
            if(D>=min(T,U) || D>cap/(K*p)) continue;
            ++nCandidates;
            cout<<"candidate "<<dec(U)<<" "<<r<<" "<<s<<" "<<p<<" "<<dec(K)<<"\n";
        }
    }
}
void generate(int r,size_t i,Z v){
    if(i==f.size()){test(r,v);return;}
    int l=f[i];
    for(int j=1;v<=H/l;++j){
        v*=l;e[i]=j;
        generate(r,i+1,v);
    }
}
int main(){
    for(auto &v:powers) v={0,1};
    for(I p=2;p<=1000000;++p){
        Z v=Z(p)*p*p;v*=v;
        for(int s=6;v<=H;++s){
            powers[s].push_back(v);
            if(v>H/p) break;
            v*=p;
        }
    }
    for(int l=2;l<=J;++l){
        primepow[l].push_back(1);
        while(primepow[l].back()<=H/l) primepow[l].push_back(primepow[l].back()*l);
    }
    for(int r=2;r<=J;++r){
        f.clear();int u=r;
        for(int l=2;l<=u;++l) if(u%l==0){
            u/=l;if(u%l==0) break;
            f.push_back(l);
        }
        if(u==1) generate(r,0,1);
    }
    cout<<"stats "<<nU<<" "<<nDegrees<<" "<<nCandidates<<"\n";
}
'''
with TemporaryDirectory() as td:
    path=Path(td)
    (path/"small.cpp").write_text(src)
    run(["g++","-std=c++17","-O3",str(path/"small.cpp"),"-o",str(path/"small")],check=True)
    lines=run([str(path/"small")],check=True,capture_output=True,text=True,timeout=275).stdout.splitlines()
print("rad(U)<=500, height 10^36: U values, degrees after preliminary bounds, candidates:",lines[-1])
assert len(lines)-1==int(lines[-1].split()[-1])
near=[]
for line in lines[:-1]:
    _,U,r,s,p,K=line.split()
    U,r,s,p,K=map(int,(U,r,s,p,K))
    F=factorint(U)
    assert prod(F)==r
    q=prod(l**(v//s) for l,v in F.items())
    k=U//q**s
    T=p**s
    a,b,c=abs(T-U),min(T,U),max(T,U)
    assert q>=2 and k>=2 and gcd(p,k*q)==1 and K==k*q and a<b and c<=10**36
    P=a*p*K
    if 3*b*b<P**3: continue
    N=prod(set(factorint(a))|set(F)|set(factorint(p)))
    if N<=10**6 and b*b>N**3:
        near.append((a,b,c,N,s,p,q,k,P,Fraction(b*b,P**3)))
print("All radical-filtered presentations reaching R>=1/3 in this branch:",near)
print("Strict hits:",[x for x in near if x[-1]>1])
assert any(x[4:9]==(5,23,9,109,45126) for x in near)
```
