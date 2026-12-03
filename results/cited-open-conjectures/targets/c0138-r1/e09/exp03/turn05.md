```python
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction
from math import gcd, prod
import subprocess, time
from sympy import factorint

# Search the same conductor-support superset. First check that an unmasked
# low-height run recovers real radical survivors, then extend the high band.
code = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=unsigned __int128;
using F=uint64_t;
const int L=999998,B=1000;
int sp[L+1];
U H=1,low,top;
vector<U> val[B+1];
int nval[B+1];
struct Div {int p; U inv,bound;};
vector<Div> odd;
Div divs[B+1];
vector<unsigned short> coarse;
F outside, passed, pairs;
string dec(U x){string s;do{s+=char('0'+x%10);x/=10;}while(x);reverse(s.begin(),s.end());return s;}
struct Hash {
    F operator()(U x)const{
        F v=F(x)^(F(x>>64)*0x9e3779b97f4a7c15ULL);
        v^=v>>29;v*=0xbf58476d1ce4e5b9ULL;return v^(v>>32);
    }
};
unordered_map<U,int,Hash> pp;
vector<F> ppbits(1<<17);
U pow10(int n){U t=1;while(n--)t*=10;return t;}
Div divisor(int p){
    U a=1;for(int i=0;i<7;i++)a*=2-U(p)*a;
    assert(a*p==1);return {p,a,(~U(0))/p};
}
bool sf(int r){
    while(r>1){int p=sp[r];r/=p;if(r%p==0)return false;}return true;
}
void init(int d){
    H=pow10(d);
    coarse.assign(d<=9?1<<19:1<<24,65535);
    for(int p=2;p<=L;p++)if(!sp[p]){
        for(int m=p;m<=L;m+=p)if(!sp[m])sp[m]=p;
        if(p>2 && p*p<=L && p<=1000)odd.push_back(divisor(p));
        for(U z=U(p)*p;z<=H;){
            pp.emplace(z,p);
            F f=Hash{}(z);
            ppbits[(f>>6)&(ppbits.size()-1)]|=F(1)<<(f&63);
            if(z>H/p)break;z*=p;
        }
    }
    for(int r=1;r<=B;r++)if(sf(r)){
        divs[r]=divisor(r/(r&-r));
        vector<U> vs{1};
        for(int t=r;t>1;t/=sp[t]){
            int p=sp[t];vector<U> ns;
            for(U x:vs)while(x<=H/p){x*=p;ns.push_back(x);}
            vs.swap(ns);
        }
        vs.shrink_to_fit();sort(vs.begin(),vs.end());val[r]=move(vs);
        for(U x:val[r]){
            auto &m=coarse[Hash{}(x)&(coarse.size()-1)];
            if(r<m)m=r;
        }
    }
}
int bounded_rad(U z,int lim){
    assert(z);
    if(lim<=B && coarse[Hash{}(z)&(coarse.size()-1)]>lim)return 0;
    int r=1;
    if(!(z&1)){
        r=2;lim/=2;
        F t=F(z);
        z>>=t?__builtin_ctzll(t):64+__builtin_ctzll(F(z>>64));
    }
    if(z==1)return r;
    for(const Div &v:odd){
        if(v.p*v.p>lim)break;
        U q=z*v.inv;
        if(q>v.bound)continue;
        r*=v.p;lim/=v.p;
        do{z=q;q=z*v.inv;}while(q<=v.bound);
        if(z==1)return r;
    }
    if(z<=U(lim) && sp[int(z)]==int(z))return r*int(z);
    F f=Hash{}(z);
    if(!(ppbits[(f>>6)&(ppbits.size()-1)]&(F(1)<<(f&63))))return 0;
    auto it=pp.find(z);return it!=pp.end() && it->second<=lim?r*it->second:0;
}
bool member(int u,U z){
    if(!(z&1) && (u&1))return false;
    if((u&1)==0 && (z&1))return false;
    auto d=divs[u];
    if(z*d.inv>d.bound)return false;
    return binary_search(val[u].begin(),val[u].begin()+nval[u],z);
}
void emit(U x,U y,U z,U c,int N){
    U a=min({x,y,z}),b=c-a;
    assert(a<b && N%2==0 && N<=L && low<c && c<=top);
    ++outside;
    if(b<=1000000000 && b*b<=U(N)*N*N)return;
    ++passed;cout<<"screen "<<dec(a)<<" "<<dec(b)<<" "<<dec(c)<<" "<<N<<endl;
}
template<class Fn> void visit(int i,int j,Fn fn){
    if(nval[i]>nval[j])swap(i,j);
    const auto &ys=val[j];
    auto end=ys.begin()+nval[j],high=upper_bound(ys.begin(),end,low/2);
    for(int t=0;t<nval[i];t++){
        U x=val[i][t];
        auto st=(x<=low/2?high:ys.begin());pairs+=end-st;
        for(auto it=st;it!=end;++it){
            U y=*it,c=x+y;
            if(c>low && c<=top)fn(x,y,c,c);
            c=max(x,y);if(c>low)fn(x,y,c-min(x,y),c);
        }
    }
}
void band(U lower,U upper){
    low=lower;top=upper;outside=passed=pairs=0;
    for(int r=1;r<=B;r++)
        nval[r]=upper_bound(val[r].begin(),val[r].end(),top)-val[r].begin();
    for(int i=1;i*i*i<=L;i++){
        if(nval[i])for(int j=i+1;i*j*j<=L;j++){
            if(!nval[j] || gcd(i,j)!=1)continue;
            int ij=i*j,lim=L/ij;
            vector<int> hs;
            F cart=F(nval[i])*nval[j],cost=0;
            if(lim<=B){
                for(int h=j+1;h<=lim;h++){
                    if(!nval[h] || gcd(ij,h)!=1 || ((ij*h)&1))continue;
                    hs.push_back(h);
                    cost+=min({cart,F(nval[i])*nval[h],F(nval[j])*nval[h]});
                    if(cost>2*cart)break;
                }
            }
            if(lim<=B && cost<=2*cart){
                for(int h:hs){
                    int r=i,t=j,u=h;
                    if(nval[r]>nval[u])swap(r,u);
                    if(nval[t]>nval[u])swap(t,u);
                    visit(r,t,[&](U x,U y,U z,U c){
                        if(member(u,z))emit(x,y,z,c,ij*h);
                    });
                }
            }else{
                visit(i,j,[&](U x,U y,U z,U c){
                    int h=bounded_rad(z,lim);
                    if(h>j)emit(x,y,z,c,ij*h);
                });
            }
        }
        cout<<"slice "<<dec(low)<<" "<<dec(top)<<" "<<i<<" "<<pairs<<" "<<outside<<" "<<passed<<endl;
    }
}
int main(int argc,char **argv){
    int d=stoi(argv[1]);init(d);
    assert(bounded_rad(6436341,327)==327 && bounded_rad(6436341,326)==0);
    if(d==9)band(0,H);
    else{band(pow10(31),pow10(35));band(pow10(35),H);}
}
'''
# In init, test the small prime bound before its machine-int square.
code = code.replace("p>2 && p*p<=L && p<=1000", "p>2 && p<=1000 && p*p<=L")

def summarize(text, label):
    screens, slices = set(), {}
    for line in text.splitlines():
        fields = line.split()
        if fields[0] == "slice":
            lo,hi,i,pairs,total,passed = map(int, fields[1:])
            slices[lo,hi] = (i,pairs,total,passed)
        elif fields[0] == "screen":
            a,b,c,N = map(int, fields[1:])
            assert a+b == c and a<b and gcd(a,b)==1 and b*b>N**3
            assert prod(factorint(a*b*c)) == N and (a,b,c,N) not in screens
            screens.add((a,b,c,N))
    pure, rows = set(), []
    for a,b,c,N in sorted(screens):
        for A,T in ((b,c),(c,b)):
            fa,ft = factorint(A),factorint(T)
            g = gcd(*fa.values())
            for s in range(4,g+1):
                if g%s: continue
                pure.add((a,b,c))
                p=prod(l**(e//s) for l,e in fa.items())
                q=prod(l**(e//s) for l,e in ft.items())
                k=T//q**s
                if k<2 or gcd(p,k*q)!=1 or p*q<=1: continue
                P=a*p*k*q
                assert A==p**s and T==k*q**s and abs(A-T)==a
                rows.append((Fraction(b*b,P**3),p,q,k,s,A-T,b*b-P**3))
    print(label,"last complete slices (i,pairs,configurations,screen):",slices)
    print("distinct screen",len(screens),"pure",len(pure),"assignments",len(rows),
          "best",max(rows,default=None),"positive",[r for r in rows if r[-1]>0],flush=True)
    if label=="low control":
        assert (2,6436341,6436343,15042) in screens
        assert any(r[1:6]==(23,9,109,5,2) for r in rows)
        print("control screen triples:",sorted(screens),flush=True)
    elif screens:
        print("high screen triples:",sorted(screens),flush=True)

start=time.monotonic()
with TemporaryDirectory(dir=Path.cwd()) as temp:
    exe=str(Path(temp).resolve()/"gapscan")
    subprocess.run(["g++","-x","c++","-std=c++17","-O3","-","-o",exe],
                   input=code,text=True,check=True)
    for digits,label in ((9,"low control"),(38,"high extension")):
        dest=Path(temp)/f"out{digits}"
        with dest.open("w") as out:
            try:
                subprocess.run([exe,str(digits)],stdout=out,check=True,
                               timeout=max(1,282-(time.monotonic()-start)))
            except subprocess.TimeoutExpired:
                print("time limit:",label,"only finished slices are exhaustive",flush=True)
        summarize(dest.read_text(),label)
```
