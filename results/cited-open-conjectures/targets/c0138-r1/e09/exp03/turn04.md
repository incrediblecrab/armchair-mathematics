```python
from pathlib import Path
from tempfile import mkdtemp
import subprocess, time
from math import gcd, prod
from fractions import Fraction
from sympy import factorint

# Extend the conductor-support superset past both completed catalog heights.
# Use the two shortest lists of possible entries when a third support is known.
work = Path(mkdtemp(prefix="conductor31_", dir=Path.cwd()))
src, exe = work/"search.cpp", work/"search"
src.write_text(r'''
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=unsigned __int128;
using F=uint64_t;
const int L=999998,B=1000;
const F PREV=1000000000000000000ULL;
int sp[L+1];
vector<int> primes;
vector<U> v[B+1];
vector<F> bits[B+1];
vector<unsigned short> coarse(1<<22,65535);
U H=1,old=1;
F outside=0,passed=0,gen=0,spec=0;
string dec(U n){string s;do{s+=char('0'+n%10);n/=10;}while(n);reverse(s.begin(),s.end());return s;}
struct Hash{
    F operator()(U x)const{
        F n=F(x)^(F(x>>64)*0x9e3779b97f4a7c15ULL);
        n^=n>>29;n*=0xbf58476d1ce4e5b9ULL;return n^(n>>32);
    }
};
unordered_map<U,int,Hash> pp;
bool squarefree(int n){
    while(n>1){int p=sp[n];n/=p;if(n%p==0)return false;}return true;
}
void init(int d){
    for(int t=0;t<d;t++)H*=10;
    for(int t=0;t<30;t++)old*=10;
    for(int p=2;p<=L;p++)if(!sp[p]){
        primes.push_back(p);
        for(int m=p;m<=L;m+=p)if(!sp[m])sp[m]=p;
        for(U x=U(p)*p;x<=H;){
            pp.emplace(x,p);
            if(x>H/p)break;
            x*=p;
        }
    }
    F entries=0;
    for(int r=1;r<=B;r++)if(squarefree(r)){
        vector<U> vs{1};
        for(int n=r;n>1;n/=sp[n]){
            int p=sp[n];vector<U> next;
            for(U x:vs)while(x<=H/p){x*=p;next.push_back(x);}
            vs.swap(next);
        }
        sort(vs.begin(),vs.end());v[r]=move(vs);entries+=v[r].size();
        size_t m=1;while(m*64<v[r].size()*16)m*=2;
        bits[r].resize(m);
        for(U x:v[r]){
            F h=Hash{}(x);
            bits[r][(h>>6)&(m-1)]|=F(1)<<(h&63);
            auto &t=coarse[h&(coarse.size()-1)];
            if(r<t)t=r;
        }
    }
    cout<<"initialized H="<<dec(H)<<" list_entries="<<entries<<" prime_powers="<<pp.size()<<endl;
}
bool contains(int r,U x){
    F h=Hash{}(x);auto &b=bits[r];
    return (b[(h>>6)&(b.size()-1)]&(F(1)<<(h&63))) &&
           binary_search(v[r].begin(),v[r].end(),x);
}
int rad_le(U z,int lim){
    if(lim<=B && coarse[Hash{}(z)&(coarse.size()-1)]>lim)return 0;
    int r=1;
    for(int p:primes){
        if(p*p>lim/r)break;
        if(z%p==0){
            r*=p;do{z/=p;}while(z%p==0);
            if(z==1)return r;
        }
    }
    if(z==1)return r;
    if(z<=L && sp[int(z)]==int(z))return z<=U(lim/r)?r*int(z):0;
    auto it=pp.find(z);
    return it!=pp.end() && it->second<=lim/r?r*it->second:0;
}
void emit(U x,U y,U z,U c,int N){
    if(c<=PREV || c>H || (N<=200000 && c<=old))return;
    U a=min({x,y,z}),b=c-a;
    assert(a<b && N%2==0 && N<=L);
    ++outside;
    // c>10^18, so b>5*10^17 while N^3<10^18; no large squaring needed.
    assert(b>500000000000000000ULL);
    ++passed;cout<<"screen "<<dec(a)<<" "<<dec(b)<<" "<<dec(c)<<" "<<N<<endl;
}
template<class T> void pairs(int r,int t,T f){
    if(v[r].size()>v[t].size())swap(r,t);
    auto &ys=v[t];
    auto high=upper_bound(ys.begin(),ys.end(),U(PREV/2));
    for(U x:v[r])for(auto it=(x<=PREV/2?high:ys.begin());it!=ys.end();++it)f(x,*it);
}
void search(int i){
    if(v[i].empty())return;
    for(int j=i+1;i*j*j<=L;j++){
        if(v[j].empty() || gcd(i,j)!=1)continue;
        int ij=i*j,lim=L/ij;
        vector<int> hs;
        bool individual=false;
        if(lim<=B){
            F cost=0,cart=F(v[i].size())*v[j].size();
            for(int h=j+1;h<=lim;h++){
                if(v[h].empty() || gcd(ij,h)!=1 || ((ij*h)&1))continue;
                if(H<=old && ij*h<=200000)continue;
                hs.push_back(h);
                F x=v[i].size(),y=v[j].size(),z=v[h].size();
                cost+=min({x*y,x*z,y*z});
            }
            if(hs.empty())continue;
            individual=cost<=cart;
        }
        if(individual){
            for(int h:hs){
                int r=i,t=j,u=h,N=ij*h;
                if(v[r].size()>v[u].size())swap(r,u);
                if(v[t].size()>v[u].size())swap(t,u);
                pairs(r,t,[&](U x,U y){
                    ++spec;U z=x+y;
                    if(z>PREV && z<=H && contains(u,z))emit(x,y,z,z,N);
                    U c=max(x,y);z=c-min(x,y);
                    if(c>PREV && contains(u,z))emit(x,y,z,c,N);
                });
            }
        }else{
            pairs(i,j,[&](U x,U y){
                ++gen;U z=x+y;
                if(z>PREV && z<=H){
                    int h=rad_le(z,lim);
                    if(h>j)emit(x,y,z,z,ij*h);
                }
                U c=max(x,y);z=c-min(x,y);
                if(c>PREV){
                    int h=rad_le(z,lim);
                    if(h>j)emit(x,y,z,c,ij*h);
                }
            });
        }
    }
}
int main(int argc,char**argv){
    int digits=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]);
    assert(digits>=19 && digits<=38 && lo>=1 && hi<=99);
    init(digits);
    assert(rad_le(6436341,327)==327 && rad_le(6436341,326)==0);
    assert(contains(327,6436341) && contains(23,6436343) && contains(2,2));
    for(int i=lo;i<=hi;i++){
        search(i);
        cout<<"through "<<i<<" generic_pairs="<<gen<<" individual_pairs="<<spec
            <<" outside="<<outside<<" screen="<<passed<<endl;
    }
}
''')
subprocess.run(["g++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
out=work/"out31"
print("workspace",work,flush=True)
start=time.monotonic()
with out.open("w") as f:
    try:
        subprocess.run([str(exe),"31","1","99"],stdout=f,timeout=265,check=True)
    except subprocess.TimeoutExpired:
        print("time limit; only completed first-radical slices are exhaustive")
lines=out.read_text().splitlines()
print("elapsed seconds",int(time.monotonic()-start))
print("initialization:",lines[:1],"last completed:",[t for t in lines if t.startswith("through ")][-1:])
screen=set()
for line in lines:
    if line.startswith("screen "):
        a,b,c,N=map(int,line.split()[1:])
        assert a+b==c and a<b and gcd(a,b)==1 and prod(factorint(a*b*c))==N and b*b>N**3
        screen.add((a,b,c,N))
pure,eligible=set(),[]
for a,b,c,N in sorted(screen):
    print("screen:",a,b,c,N)
    for A,T in ((b,c),(c,b)):
        fa,ft=factorint(A),factorint(T)
        g=gcd(*fa.values())
        for s in range(4,g+1):
            if g%s: continue
            pure.add((a,b,c))
            p=prod(l**(e//s) for l,e in fa.items())
            q=prod(l**(e//s) for l,e in ft.items())
            k=T//q**s
            if k<2 or gcd(p,k*q)!=1 or p*q<=1: continue
            P=a*p*k*q
            eligible.append((Fraction(b*b,P**3),p,q,k,s,A-T,b*b-P**3))
print("distinct radical screen",len(screen),"distinct pure-power",len(pure),
      "eligible before convergence",len(eligible),"best",max(eligible,default=None),
      "positive",[r for r in eligible if r[-1]>0])
```
