```python
import os
import shutil
import subprocess
import tempfile
from collections import Counter
from fractions import Fraction
from math import factorial, prod

# Only the C++ standard library is needed. All DVV moments and all
# coefficients in the connected/disconnected conversion are exact integers.
source = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>

using U = uint64_t;
using K = unsigned __int128;
using Z = std::vector<U>;  // nonnegative integer, little-endian base 2^64
void trim(Z& x) { while (!x.empty() && !x.back()) x.pop_back(); }
Z fromK(K k) {
    Z x{U(k),U(k>>64)};
    trim(x);
    return x;
}
void addmul(Z& x,const Z& a,U b) {
    if (!b || a.empty()) return;
    if (x.size()<a.size()) x.resize(a.size());
    U carry=0;
    size_t i=0;
    for (;i<a.size();++i) {
        K t=K(a[i])*b+x[i]+carry;
        x[i]=U(t); carry=U(t>>64);
    }
    while (carry && i<x.size()) {
        K t=K(x[i])+carry;
        x[i++]=U(t); carry=U(t>>64);
    }
    if (carry) x.push_back(carry);
}
void mul(Z& x,const Z& a,const Z& b) {
    x.assign(a.size()+b.size(),0);
    for (size_t i=0;i<a.size();++i) {
        U carry=0;
        for (size_t j=0;j<b.size();++j) {
            K t=K(a[i])*b[j]+x[i+j]+carry;
            x[i+j]=U(t); carry=U(t>>64);
        }
        x[i+b.size()]=carry;
    }
    trim(x);
}
void sub(Z& x,const Z& y) {
    assert(x.size()>=y.size());
    U borrow=0;
    size_t i=0;
    for (;i<y.size();++i) {
        U old=x[i];
        x[i]=old-y[i]-borrow;
        borrow=(old<y[i] || (old==y[i] && borrow));
    }
    while (borrow) {
        assert(i<x.size());
        borrow=(x[i]--==0);
        ++i;
    }
    trim(x);
}
U divsmall(Z& x,U b) {
    U rem=0;
    for (size_t i=x.size();i--;) {
        K t=(K(rem)<<64)|x[i];
        x[i]=U(t/b); rem=U(t%b);
    }
    trim(x);
    return rem;
}
int v7(K x) {
    assert(x);
    int v=0;
    while (x%7==0) { x/=7; ++v; }
    return v;
}
int v7(Z x) {
    assert(!x.empty());
    int v=0;
    while (!divsmall(x,1977326743ULL)) v+=11; // 7^11
    // The failed division changed x, so the remaining valuation must
    // instead be taken from its remainder. Handled by val7 below.
    return v;
}
int val7(Z x) {
    assert(!x.empty());
    int v=0;
    for (;;) {
        U r=divsmall(x,1977326743ULL);
        if (r) return v+v7(K(r));
        v+=11;
    }
}
struct Hash {
    size_t operator()(K k) const {
        U x=U(k)+0x9e3779b97f4a7c15ULL*U(k>>64);
        x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
        x=(x^(x>>27))*0x94d049bb133111ebULL;
        return x^(x>>31);
    }
};
using Table=std::unordered_map<K,Z,Hash>;
struct Entry { K key; Z A,H; int shift; };
std::array<std::vector<Entry>,61> poly;
std::unordered_map<K,int,Hash> dest;
Table prevrow,row;
int s,m[61]{},vd[62]{};
K stride[61],fac[31],L;
Z single[61];
std::map<int,int> hist;
bool first7=true,firstexcess=true;
int first(U q) { return __builtin_ctzll(q); }
U bit(int w) { return U(1)<<w; }
U take(U q,int w) { return --m[w] ? q : q^bit(w); }
U put(U q,int w) { ++m[w]; return q|bit(w); }

// M = 8^((2 sum d+n)/3) prod (2d+1)!! times the disconnected moment.
// acc adds c*M to out. At a node there are at most two tau_0 marks,
// so no exceptional genus-zero triple can occur in string reduction.
void acc(Z& out,U c,K k,U mask,int n,int z,int o) {
    if (!z) {
        for (int j=0;j<o;++j) c*=8*(2*(s-3)+3*(n+j))+1;
        addmul(out,prevrow.at(k),c);
        return;
    }
    if (o) acc(out,c*24*o,k,mask,n,z,o-1);
    for (U q=mask;q;q&=q-1) {
        int v=first(q),cnt=m[v];
        U rm=take(mask,v);
        K rk=k-stride[v];
        if (v>1) { rm=put(rm,v-1); rk+=stride[v-1]; }
        acc(out,c*8*cnt*(2*v+3),rk,rm,n-(v==1),z-1,o+(v==1));
        if (v>1) --m[v-1];
        ++m[v];
    }
}
void eval(K k,U mask,int n) {
    int w=first(mask);
    Z val;
    if (n==1) val=single[s];
    else {
        K rk=k-stride[w];
        U rm=take(mask,w);
        for (U q=rm;q;q&=q-1) {
            int v=first(q);
            addmul(val,row.at(rk-stride[v]+stride[w+v]),8*m[v]*(2*v+3));
        }
        for (int a=0;2*a<=w-1;++a) {
            int b=w-1-a;
            K ck=rk;
            U cm=rm;
            if (a>=2) { cm=put(cm,a-1); ck+=stride[a-1]; }
            if (b>=2) { cm=put(cm,b-1); ck+=stride[b-1]; }
            acc(val,a==b?4:8,ck,cm,n-1+(a>=2)+(b>=2),
                (a==0)+(b==0),(a==1)+(b==1));
            if (b>=2) --m[b-1];
            if (a>=2) --m[a-1];
        }
        ++m[w];
    }
    if (w>=2) {
        K scale=L;
        int shift=0;
        for (U q=mask;q;q&=q-1) {
            int v=first(q);
            scale/=fac[m[v]];
            shift+=m[v]*vd[v+1];
        }
        Z A,H;
        mul(A,val,fromK(scale));
        mul(H,A,fromK(L*n));
        dest.emplace(k,int(poly[s].size()));
        poly[s].push_back({k,std::move(A),std::move(H),shift+v7(scale*n)});
    }
    row.emplace(k,std::move(val));
}
void enumerate(int left,int hi,int lo,K k,U mask,int n) {
    for (int w=std::min(left,hi);w>=lo;--w) {
        if (left!=w && left-w<lo) continue;
        ++m[w];
        if (left==w) eval(k+stride[w],mask|bit(w),n+1);
        else enumerate(left-w,w,lo,k+stride[w],mask|bit(w),n+1);
        --m[w];
    }
}
void inspect(const Entry& a) {
    bool check=(s==33 && a.key==3*stride[2]+3*stride[9]);
    if (s!=60 && !check) return;
    int e=std::max(0,a.shift-val7(a.H));
    bool cert=check;
    if (s==60) {
        ++hist[e];
        cert=(a.key==5*stride[2]+stride[4]+2*stride[23]);
        if (first7 && e==7) { first7=false; cert=true; }
        if (firstexcess && e>7) { firstexcess=false; cert=true; }
    }
    if (!cert) return;
    std::cout<<"CERT "<<1+s/3<<' '<<e<<' ';
    K k=a.key;
    for (int w=1;k;++w) {
        int base=60/w+1,cnt=int(k%base);
        k/=base;
        for (int j=0;j<cnt;++j) std::cout<<w+1<<',';
    }
    std::cout<<' '<<std::hex<<a.H.back();
    for (size_t i=a.H.size()-1;i--;) std::cout<<std::setfill('0')<<std::setw(16)<<a.H[i];
    std::cout<<std::dec<<std::endl;
}
int main() {
    auto start=std::chrono::steady_clock::now();
    /*SINGLES*/
    fac[0]=1;
    for (int j=1;j<=30;++j) fac[j]=fac[j-1]*j;
    L=fac[30];
    K radix=1;
    for (int w=1;w<=60;++w) {
        stride[w]=radix;
        assert(radix<=(~K(0))/(60/w+1));
        radix*=60/w+1;
    }
    for (int d=1;d<=61;++d) vd[d]=vd[d-1]+v7(K(2*d+1));
    std::array<int,61> counts{};
    counts[0]=1;
    for (int w=1;w<=60;++w)
        for (int j=w;j<=60;++j) counts[j]+=counts[j-w];
    prevrow.emplace(0,Z{1});
    Z scratch;
    for (s=3;s<=60;s+=3) {
        int restricted=counts[s]-counts[s-1];
        int states=(s==60 ? restricted : counts[s]);
        dest.clear(); dest.reserve(restricted);
        row.clear(); row.reserve(states);
        poly[s].reserve(restricted);
        enumerate(s,s,s==60?2:1,0,0,0);
        assert(int(row.size())==states && int(poly[s].size())==restricted);
        prevrow.swap(row);
        row.clear();
        // A_alpha=L*M_alpha/prod m_i!. With E counting marks,
        // (E log Aformal)*Aformal=E Aformal gives
        // H_alpha=L*n*C_alpha/prod m_i!, for connected C.
        for (int u=3;u<s;u+=3)
            for (const Entry& a:poly[u])
                for (const Entry& b:poly[s-u]) {
                    mul(scratch,a.H,b.A);
                    sub(poly[s][dest.at(a.key+b.key)].H,scratch);
                }
        for (Entry& a:poly[s]) {
            U r1=divsmall(a.H,U(fac[20])), r2=divsmall(a.H,U(L/fac[20]));
            assert(r1==0 && r2==0);
            inspect(a);
        }
        if (s%15==0 || s>=51)
            std::cout<<"weight "<<s<<" restricted "<<restricted<<" seconds "
                     <<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()
                     <<std::endl;
    }
    int total=0;
    for (auto [e,n]:hist) { std::cout<<"EXP "<<e<<' '<<n<<std::endl; total+=n; }
    assert(total==134647);
    std::cout<<"EXHAUSTED "<<total<<std::endl;
}
"""

df = [prod(range(1, 2*d+2, 2)) for d in range(62)]
initializers = []
for s in range(3, 61, 3):
    g = 1+s//3
    x, rem = divmod(8**(2*g-1)*df[s+1], 24**g*factorial(g))
    assert not rem
    limbs = []
    while x:
        limbs.append(str(x % 2**64)+"ULL")
        x //= 2**64
    initializers.append(f"single[{s}]={{"+",".join(limbs)+"};")
source = source.replace("/*SINGLES*/", "\n".join(initializers))

cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
with tempfile.TemporaryDirectory(dir=".") as d:
    exe = os.path.abspath(os.path.join(d, "exact_dvv"))
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=source, text=True, check=True)
    with subprocess.Popen([exe], stdout=subprocess.PIPE, text=True) as p:
        for line in p.stdout:
            if not line.startswith("CERT "):
                print(line.rstrip(), flush=True)
                continue
            _, g, e, degrees, h = line.split()
            ds = tuple(map(int, degrees.rstrip(",").split(",")))
            g, e = int(g), int(e)
            assert sum(ds)-len(ds) == 3*g-3
            scale = factorial(30)//prod(factorial(m) for m in Counter(ds).values())
            x, rem = divmod(int(h, 16), scale*len(ds))
            assert not rem
            I = Fraction(x, 8**(2*g-2+len(ds))*prod(df[t] for t in ds))
            cofactor = I.denominator//7**e
            assert cofactor*7**e == I.denominator and cofactor % 7
            if g == 12:
                assert I == Fraction(9528557906914107067681, 6269502824868986486784000)
            print("EXACT", g, ds, I, "denominator exponent", e,
                  "7-free denominator mod 7", cofactor % 7, flush=True)
        assert p.wait() == 0
```
