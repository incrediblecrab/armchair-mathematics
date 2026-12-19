```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from math import gcd, prod
from fractions import Fraction
from sympy import factorint

# Offline reconstruction, not a count of ecdata rows. For an odd prime dividing
# a primitive gap triple, j=256*(a*a+a*b+b*b)^3/(a*b*c)^2 has negative valuation.
# Thus every conductor <=500000 in the target implies rad(abc)<=1000000.
# Enumerate all power-bearing triples in that superset up to a stated height.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using Z=uint64_t;
using Wide=__uint128_t;
constexpr int C=1000000, L=707;
constexpr Z H=1000000000000000000ULL;
int rad[C+1];
vector<int> primes;
vector<Z> vals[L+1];
unordered_map<Z,int> pp;
set<array<Z,4>> survivors;
Z tested=0, passing=0;

void makevals(int r, const vector<int>& f, size_t i, Z n){
    if(i==f.size()){vals[r].push_back(n);return;}
    Z p=f[i];
    while(n<=H/p){n*=p;makevals(r,f,i+1,n);}
}

// Strip small primes. Once the square of the next possible prime exceeds
// the remaining radical budget, at most one distinct prime can remain.
int bounded_rad(Z n, int B, const vector<int>& trial){
    int acc=1;
    for(int p:trial){
        if(n<=C || p*p>B) break;
        if(n%p) continue;
        acc*=p; B/=p;
        do{n/=p;}while(n%p==0);
    }
    int rest;
    if(n<=C) rest=rad[n];
    else{
        auto it=pp.find(n);
        if(it==pp.end()) return 0;
        rest=it->second;
    }
    return rest<=B ? acc*rest : 0;
}

void check(Z T,Z V,Z W,Z a,Z b,Z c,int rt,int rv,int B,const vector<int>& trial){
    ++tested;
    int rw=bounded_rad(W,B,trial);
    if(!rw || rw<rv) return;
    Z N=Z(rt)*rv*rw;
    if(Wide(b)*b<=Wide(N)*N*N) return;
    ++passing;
    survivors.insert({a,b,c,N});
}

int main(){
    fill(rad+1,rad+C+1,1);
    for(int i=2;i<=C;++i) if(rad[i]==1){
        primes.push_back(i);
        for(int j=i;j<=C;j+=i) rad[j]*=i;
        for(Z v=i;v<=H/i;){
            v*=i;
            if(v>C) pp.emplace(v,i);
        }
    }
    for(int r=1;r<=L;++r) if(rad[r]==r){
        vector<int> f;
        for(int p:primes){if(p>r) break;if(r%p==0)f.push_back(p);}
        makevals(r,f,0,1);
        sort(vals[r].begin(),vals[r].end());
    }
    set<Z> powers;
    for(Z p=2;p*p*p*p<=H;++p){
        Z v=p*p*p*p;
        for(;;){
            powers.insert(v);
            if(v>H/p) break;
            v*=p;
        }
    }
    // Obtain rad(T) from its generating base, avoiding factorization of T.
    unordered_map<Z,int> rtmap;
    for(Z p=2;p*p*p*p<=H;++p)
        for(Z v=p*p*p*p;;){
            rtmap.emplace(v,rad[p]);
            if(v>H/p) break;
            v*=p;
        }

    for(Z T:powers){
        int rt=rtmap.at(T);
        for(int rv=1;Z(rt)*rv*rv<=C;++rv){
            if(vals[rv].empty() || gcd(rt,rv)!=1) continue;
            Z lb=Z(rt)*rv*rv;
            if(Wide(T)*T<=Wide(lb)*lb*lb) continue;
            int B=C/(rt*rv);
            vector<int> trial;
            for(int p:primes){
                if(p*p>B) break;
                if((rt*rv)%p) trial.push_back(p);
            }
            // V is the smaller-radical one of the two terms other than T.
            // If T is b or c, necessarily V<2T.
            for(Z V:vals[rv]){
                if(V>=2*T) break;
                if(V<T){
                    if(T+V<=H) check(T,V,T+V,V,T,T+V,rt,rv,B,trial);
                    Z W=T-V;
                    if(W!=V) check(T,V,W,min(V,W),max(V,W),T,rt,rv,B,trial);
                }else if(V>T) check(T,V,V-T,V-T,T,V,rt,rv,B,trial);
            }
        }
    }
    cout<<"stats "<<powers.size()<<" "<<tested<<" "<<passing<<" "<<survivors.size()<<"\n";
    for(auto x:survivors) cout<<x[0]<<" "<<x[1]<<" "<<x[2]<<" "<<x[3]<<"\n";
}
'''
with TemporaryDirectory() as td:
    path = Path(td)
    (path/"scan.cpp").write_text(src)
    run(["g++", "-std=c++17", "-O3", str(path/"scan.cpp"), "-o", str(path/"scan")], check=True)
    lines = run([str(path/"scan")], check=True, capture_output=True, text=True, timeout=270).stdout.splitlines()
print("height=10^18, radical<=10^6; distinct powers, oriented checks, passes before/after dedup:", lines[0])
rows = [tuple(map(int,line.split())) for line in lines[1:]]
assert len(rows) == int(lines[0].split()[-1])
orientations = []
for a,b,c,N in rows:
    fs = {t:factorint(t) for t in (a,b,c)}
    assert a < b and a+b == c and gcd(a,b)==1
    assert b*b>N**3 and N==prod(set().union(*fs.values()))<=10**6
    for T,U in ((b,c),(c,b)):
        e=gcd(*fs[T].values())
        for s in range(4,e+1):
            if e%s: continue
            p=prod(l**(v//s) for l,v in fs[T].items())
            q=prod(l**(v//s) for l,v in fs[U].items())
            k=U//q**s
            assert p**s==T and k*q**s==U and gcd(p,k*q)==1
            P=a*p*k*q
            orientations.append((a,b,c,N,s,p,q,k,P,Fraction(b*b,P**3)))
print("All radical-surviving power triples:", rows)
print("Power orientations/degrees:",len(orientations))
for x in orientations:
    print("a,b,c,N,s,p,q,k,P,R:",x)
assert any(x[4:9]==(5,23,9,109,45126) for x in orientations)
print("Strict hits with k>=2 and q>=2:",[x for x in orientations if x[7]>=2 and x[6]>=2 and x[-1]>1])
```
