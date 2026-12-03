```python
from pathlib import Path
import tempfile, subprocess

# Recover normalized root configurations without the missing ecdata files.
# In increasing order i<j<h of the radicals of the three entries, i*j^2
# is at most rad(abc) <= 2*499999. Thus only small i,j need enumerating.
# z=x+y and z=|x-y| are the two ways to complete the root configuration.
work = Path(tempfile.mkdtemp(prefix="frey_gap_", dir=Path.cwd()))
src = work/"gaps.cpp"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using u64=uint64_t;
using wide=unsigned __int128;
constexpr int L=999998, B=4096, MASK=(1<<22)-1;
int sp[L+1];
vector<int> primes;
template<class U> string dec(U x){
    if (!x) return "0";
    string s;
    while(x){s.push_back('0'+int(x%10)); x/=10;}
    reverse(s.begin(),s.end()); return s;
}
template<class U> struct Hash{
    size_t operator()(U x) const {
        u64 v=(u64)x;
        if constexpr(sizeof(U)>8) v^=u64(x>>64)*0x9e3779b97f4a7c15ULL;
        v^=v>>30; v*=0xbf58476d1ce4e5b9ULL; return v^(v>>27);
    }
};
template<class U> struct Search{
    U H,oldH=1;
    vector<vector<U>> vals;
    unordered_map<U,int,Hash<U>> small, primepower;
    vector<unsigned short> filter;
    map<int,u64> bycount;
    u64 pairs=0,outside=0,passed=0;
    Search(int digits):H(1),vals(1001),filter(MASK+1,65535){
        for(int i=0;i<digits;i++) H*=10;
        if constexpr(sizeof(U)>8){for(int i=0;i<30;i++) oldH*=10;}
        for(int p:primes){
            for(U v=U(p)*p;v<=H;){
                primepower.emplace(v,p);
                if(v>H/p) break;
                v*=p;
            }
        }
        for(int r=1;r<=B;r++){
            int t=r; vector<int> ps;
            while(t>1){
                int p=sp[t]; t/=p;
                if(t%p==0) break;
                ps.push_back(p);
            }
            if(t!=1) continue;
            vector<U> vs{1};
            for(int p:ps){
                vector<U> next;
                U cap=H/p;
                for(U x:vs) while(x<=cap){x*=p; next.push_back(x);}
                vs.swap(next);
            }
            for(U v:vs){
                small.emplace(v,r);
                auto &e=filter[Hash<U>{}(v)&MASK]; e=min<int>(e,r);
            }
            if(r<=1000){sort(vs.begin(),vs.end()); vals[r]=move(vs);}
        }
    }
    int rad_le(U z,int lim){
        if(lim<=B){
            if(filter[Hash<U>{}(z)&MASK]>lim) return 0;
            auto it=small.find(z);
            return it!=small.end() && it->second<=lim ? it->second : 0;
        }
        int r=1;
        for(int l:primes){
            if(l*l>lim/r) break;
            if(z%l==0){
                r*=l;
                do{z/=l;}while(z%l==0);
                if(z==1) return r;
            }
        }
        if(z==1) return r;
        if(z<=L && sp[(int)z]==(int)z)
            return z<=U(lim/r)?r*(int)z:0;
        auto it=primepower.find(z);
        return it!=primepower.end() && it->second<=lim/r ? r*it->second:0;
    }
    void test(int i,int j,int lim,U x,U y,U z,bool sum){
        U c=sum?z:max(x,y);
        if(c<=1000000000 || c>H) return;
        int h=rad_le(z,lim);
        if(h<=j) return;
        int N=i*j*h;
        assert(N<=L && N%2==0);
        if(N<=200000){
            if constexpr(sizeof(U)<=8) return;
            else if(c<=oldH) return;
        }
        outside++;
        U a=sum?min(x,y):min(z,min(x,y)), b=c-a;
        if(a>=b) return;
        if(b<=1000000000 && wide(b)*b<=wide(N)*N*N) return;
        passed++;
        int cnt=0,t=N;
        while(t>1){cnt++; t/=sp[t];}
        bycount[cnt-1]++;
        cout<<"screen "<<dec(a)<<" "<<dec(b)<<" "<<dec(c)<<" "<<N<<"\n";
    }
    void run(int lo,int hi){
        assert(rad_le(U(6436341),L/46)==327);
        assert(rad_le(U(6436341),327)==327 && rad_le(U(6436341),326)==0);
        for(int i=lo;i<=hi && i*i*i<=L;i++){
            if(vals[i].empty()) continue;
            for(int j=i+1;i*j*j<=L;j++){
                if(vals[j].empty() || gcd(i,j)!=1) continue;
                int lim=L/(i*j);
                for(U x:vals[i]){
                    auto begin=vals[j].begin();
                    if(x<=500000000)
                        begin=upper_bound(begin,vals[j].end(),U(500000000));
                    for(auto it=begin;it!=vals[j].end();++it){
                        U y=*it;
                        ++pairs;
                        test(i,j,lim,x,y,x+y,true);
                        test(i,j,lim,x,y,max(x,y)-min(x,y),false);
                    }
                }
            }
        }
        cout<<"summary H="<<dec(H)<<" first_rad="<<lo<<":"<<hi
            <<" pairs="<<pairs<<" outside="<<outside<<" screen="<<passed
            <<" odd_prime_counts=";
        for(auto kv:bycount) cout<<kv.first<<":"<<kv.second<<",";
        cout<<endl;
    }
};
int main(int argc,char**argv){
    for(int p=2;p<=L;p++) if(!sp[p]){
        primes.push_back(p);
        for(int m=p;m<=L;m+=p) if(!sp[m]) sp[m]=p;
    }
    int d=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]);
    assert(d>=10 && d<=37 && lo>=1 && hi<=99);
    if(d<=18) Search<u64>(d).run(lo,hi); else Search<wide>(d).run(lo,hi);
}
''')
exe=work/"gaps"
subprocess.run(["g++","-std=c++17","-O3","-DNDEBUG",str(src),"-o",str(exe)],check=True)
print("workspace",work,flush=True)
run=subprocess.run([str(exe),"18","1","99"],capture_output=True,text=True,timeout=265,check=True)
(work/"out18").write_text(run.stdout)
print(run.stdout,flush=True)

from math import gcd,prod
from sympy import factorint
from fractions import Fraction
def presentations(text):
    pure, rows = set(), []
    for line in text.splitlines():
        if not line.startswith("screen "): continue
        a,b,c,N=map(int,line.split()[1:])
        assert a+b==c and a<b and gcd(a,b)==1 and prod(factorint(a*b*c))==N and b*b>N**3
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
                rows.append((Fraction(b*b,P**3),p,q,k,s,A-T,b*b-P**3))
    print("distinct pure-power triples",len(pure),"eligible assignments before convergence",len(rows))
    print("positive certificates",[row for row in rows if row[-1]>0],"maximum",max(rows,default=None))
presentations(run.stdout)
```
