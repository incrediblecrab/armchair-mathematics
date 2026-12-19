```python
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction
from math import factorial, prod
import shutil
import subprocess

# Same integer, disconnected DVV normalization as in turn 1.
# Use a self-contained nonnegative integer type instead of Boost.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using W=uint32_t;
struct B {
    static constexpr U base=1000000000;
    vector<W> a;
    B(W x=0) { if(x) a.push_back(x); }
    void trim() { while(!a.empty()&&!a.back()) a.pop_back(); }
    void add(const B& b,W c) {
        if(!c||b.a.empty()) return;
        if(a.size()<b.a.size()) a.resize(b.a.size());
        U carry=0; size_t i=0;
        for(;i<b.a.size();++i) {
            U z=U(c)*b.a[i]+a[i]+carry;
            a[i]=z%base; carry=z/base;
        }
        while(carry) {
            if(i==a.size()) a.push_back(0);
            U z=a[i]+carry; a[i++]=z%base; carry=z/base;
        }
    }
    void times(W c) {
        U carry=0;
        for(W& x:a) { U z=U(x)*c+carry; x=z%base; carry=z/base; }
        while(carry) { a.push_back(carry%base); carry/=base; }
    }
    void divide_exact(W d) {
        U r=0;
        for(size_t i=a.size();i--;) {
            U z=r*base+a[i]; a[i]=z/d; r=z%d;
        }
        assert(!r); trim();
    }
    void sub(const B& b) {
        assert(a.size()>=b.a.size());
        W borrow=0;
        for(size_t i=0;i<b.a.size()||borrow;++i) {
            assert(i<a.size());
            W y=borrow+(i<b.a.size()?b.a[i]:0);
            borrow=a[i]<y;
            a[i]=a[i]+(borrow?base:0)-y;
        }
        trim();
    }
    static B product(const B& x,const B& y) {
        B b;
        b.a.resize(x.a.size()+y.a.size());
        for(size_t i=0;i<x.a.size();++i) {
            U carry=0;
            for(size_t j=0;j<y.a.size();++j) {
                U z=U(x.a[i])*y.a[j]+b.a[i+j]+carry;
                b.a[i+j]=z%base; carry=z/base;
            }
            b.a[i+y.a.size()]=carry;
        }
        b.trim(); return b;
    }
    void print() const {
        assert(!a.empty());
        cout<<a.back();
        for(size_t i=a.size()-1;i--;) cout<<setw(9)<<setfill('0')<<a[i];
    }
};

constexpr int M=67;
using S=array<int,M+1>;
array<U,M+1> p;
W choose_[35][35];
unordered_map<U,B> A,C;

U mul(U x,U y) {
    assert(y && x<=numeric_limits<U>::max()/y);
    return x*y;
}
S decode(U k) {
    S s{};
    for(int d=2;k!=1&&d<=M;++d)
        while(k%p[d]==0) { ++s[d]; k/=p[d]; }
    assert(k==1); return s;
}
int degree(const S& s) {
    int t=0;
    for(int d=0;d<=M;++d) t+=s[d]*(2*d+1);
    return t;
}

const B& pos(S&,U,int);
void adddisc(B& v,W c,S& s,U key,int t) {
    if(!s[0]&&!s[1]) { v.add(pos(s,key,t),c); return; }
    if(c>65535) {
        B b; adddisc(b,1,s,key,t); v.add(b,c); return;
    }
    if(s[1]) {
        --s[1];
        adddisc(v,c*(1+8*(t-3)),s,key,t-3);
        ++s[1]; return;
    }
    --s[0];
    for(int j=2;j<=M;++j) if(int m=s[j]) {
        --s[j]; ++s[j-1];
        adddisc(v,c*(8*m*(2*j+1)),s,mul(key/p[j],p[j-1]),t-3);
        --s[j-1]; ++s[j];
    }
    if(int z=s[0];z>=2) {
        s[0]-=2;
        adddisc(v,c*(4*z*(z-1)),s,key,t-3);
        s[0]+=2;
    }
    ++s[0];
}
const B& pos(S& s,U key,int t) {
    auto it=A.find(key);
    if(it!=A.end()) return it->second;
    assert(t%3==0 && !s[0] && !s[1]);
    int d=2;
    while(d<=M&&!s[d]) ++d;
    assert(d<=M);
    --s[d]; U k=key/p[d]; B v;
    for(int j=d;j<=M;++j) if(int m=s[j]) {
        int h=d+j-1; assert(h<=M);
        --s[j]; ++s[h];
        adddisc(v,8*m*(2*j+1),s,mul(k/p[j],p[h]),t-3);
        ++s[j]; --s[h];
    }
    for(int a=0,b=d-2;a<=b;++a,--b) {
        ++s[a]; ++s[b];
        adddisc(v,a==b?4:8,s,mul(mul(k,p[a]),p[b]),t-3);
        --s[a]; --s[b];
    }
    ++s[d];
    return A.emplace(key,move(v)).first->second;
}
const B& pos(U k) {
    auto it=A.find(k);
    if(it!=A.end()) return it->second;
    S s=decode(k); return pos(s,k,degree(s));
}
struct Group {int d,m;};
const B& conn(U);
void subtract_parts(const vector<Group>& gs,int i,U whole,U other,
                    int w,W ways,B& v) {
    if(i==(int)gs.size()) {
        if(other!=1 && w%3==0) {
            B b=B::product(conn(whole/other),pos(other));
            if(ways!=1) b.times(ways);
            v.sub(b);
        }
        return;
    }
    auto [d,m]=gs[i];
    for(int j=0;;++j) {
        U next=U(ways)*choose_[m][j];
        assert(next<=numeric_limits<W>::max());
        subtract_parts(gs,i+1,whole,other,w,W(next),v);
        if(j==m) break;
        other=mul(other,p[d]); w+=d-1;
    }
}
const B& conn(U k) {
    auto it=C.find(k);
    if(it!=C.end()) return it->second;
    S s=decode(k); B v=pos(s,k,degree(s));
    int pivot=-1;
    for(int d=2;d<=M;++d)
        if(s[d]&&(pivot<0||s[d]<=s[pivot])) pivot=d;
    assert(pivot>=0); --s[pivot];
    vector<Group> gs;
    for(int d=2;d<=M;++d) if(s[d]) gs.push_back({d,s[d]});
    subtract_parts(gs,0,k,1,0,1,v);
    assert(!v.a.empty());
    return C.emplace(k,move(v)).first->second;
}
void emit(int g,const vector<int>& ds,U k) {
    const B& b=conn(k);
    cout<<g<<" ";
    for(int d:ds) cout<<d<<",";
    cout<<" "; b.print(); cout<<"\n";
}
void test(int g,vector<int> ds) {
    U k=1; for(int d:ds) k=mul(k,p[d]);
    emit(-g,ds,k); cout<<flush;
}
void scan(int g,int w,int n,int lo,U key,vector<int>& ds) {
    if(n==0) { assert(w==0); emit(g,ds,key); return; }
    for(int k=n==1?w:lo;k<=w/n;++k) {
        assert(k>=lo);
        ds.push_back(k+1);
        scan(g,w-k,n-1,k,mul(key,p[k+1]),ds);
        ds.pop_back();
    }
}
int main() {
    ios::sync_with_stdio(false);
    p[0]=p[1]=1; int d=2;
    for(int x=2;d<=M;++x) {
        bool ok=true;
        for(int j=2;j*j<=x;++j) if(x%j==0) {ok=false;break;}
        if(ok) p[d++]=x;
    }
    for(int i=0;i<35;++i) {
        choose_[i][0]=choose_[i][i]=1;
        for(int j=1;j<i;++j) choose_[i][j]=choose_[i-1][j-1]+choose_[i-1][j];
    }
    A[1]=B(1); B one(1);
    for(int g=2;3*g-2<=M;++g) {
        one.times(8*(6*g-7)*(6*g-5)*(2*g-1)); one.divide_exact(g);
        A[p[3*g-2]]=one;
    }
    test(2,{2,2,2});
    test(21,{3,3,3,3,3,3,3,47});
    for(int g:{22,23}) {
        if(g==22) test(g,{3,3,3,3,3,8,24,24});
        else test(g,{3,3,3,3,4,4,7,24,24});
        int w=3*g-3;
        for(int n=1;n<=w/2;++n) if((2*g+n-1)%7==0) {
            vector<int> ds; scan(g,w,n,2,1,ds);
            cout<<"END "<<g<<" "<<n<<endl;
        }
    }
}
'''
expected = {22: {6:9975, 13:15988, 20:1251, 27:30},
            23: {4:1735, 11:36043, 18:5409, 25:231, 32:2}}
refs = {2: Fraction(7,240),
        21: Fraction(4418012802473031180821050067,
                     120479517427809172526284573778110568202240000000)}
df = [prod(range(1,2*d+2,2)) for d in range(68)]
def v7(x):
    assert x>0
    e=0
    while x%7==0:
        e+=1
        x//=7
    return e
dv = list(map(v7,df))
def fraction(ds, x):
    return Fraction(x, prod(df[d] for d in ds) << sum(2*d+1 for d in ds))

with TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/"scan")
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O2",
                    "-x", "c++", "-", "-o", exe], input=src, text=True, check=True)
    proc = subprocess.Popen([exe], stdout=subprocess.PIPE, text=True)
    hist = [0]*8
    done = set()
    try:
        for line in proc.stdout:
            a,b,c = line.split()
            if a=="END":
                g,n = int(b),int(c)
                assert sum(hist)==expected[g][n] and (g,n) not in done
                done.add((g,n))
                print(f"g={g} n={n}: checked={sum(hist)} hist[0..7]={hist} excess=0",
                      flush=True)
                hist = [0]*8
                continue
            g,ds,x = int(a),tuple(map(int,b[:-1].split(","))),int(c)
            assert sum(d-1 for d in ds)==3*abs(g)-3
            if g<0:
                f = fraction(ds,x)
                if -g in refs:
                    assert refs[-g]==f
                    print("Reference matched", -g, ds, flush=True)
                else:
                    assert v7(f.denominator)==7
                    print("Lower-bound witness", -g, ds, f, flush=True)
            else:
                e = max(0,sum(dv[d] for d in ds)-v7(x))
                if e>=8:
                    print("COUNTEREXAMPLE",g,ds,fraction(ds,x),"exponent",e,flush=True)
                    break
                hist[e]+=1
        else:
            assert proc.wait()==0 and len(done)==9
            print("Both exhaustive scans completed.")
    finally:
        if proc.poll() is None:
            proc.terminate()
        proc.stdout.close()
        proc.wait()
```
