```python
import os
import shutil
import subprocess
import tempfile

# Exact disconnected DVV, tabulated by weight. A merge stays in the current
# row; a node uses only the preceding row. No global recursive cache.
source = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>

using Z = boost::multiprecision::cpp_int;
using K = unsigned __int128;
using U = uint64_t;
struct Hash {
    size_t operator()(K k) const {
        U x = U(k) + 0x9e3779b97f4a7c15ULL * U(k >> 64);
        x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
        x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    }
};
using Table = std::unordered_map<K,Z,Hash>;
struct Entry { K key; Z A, H; };
std::array<std::vector<Entry>,61> poly;
std::unordered_map<K,int,Hash> dest;
Table prevrow, row;
int s, mult[61]{}, vd[62]{};
K stride[61];
Z fact[62], df[62], single[61], L;
int hist[9]{}, checked=0;
bool printedmax=false, printedexcess=false, witness=false, crosscheck=false;

int first(U mask) { return __builtin_ctzll(mask); }
U bit(int v) { return U(1) << v; }
U remove_mark(U mask, int v) {
    if (--mult[v] == 0) mask ^= bit(v);
    return mask;
}
U add_mark(U mask, int v) { ++mult[v]; return mask | bit(v); }

// Scaled disconnected moment M = 8^((2 sum d+n)/3) prod (2d+1)!! * I_disc.
// Evaluate M on positive-weight marks plus z tau_0's and o tau_1's by
// normalized string/dilaton. Here at most two zeros can occur, so the
// exceptional <tau_0^3>_0 never contributes. The exceptional <tau_1>_1
// accounts for the +1 in each dilaton multiplier.
Z aux(K key, U mask, int npos, int z, int o) {
    if (!z) {
        Z x=prevrow.at(key);
        for (int j=0;j<o;++j) x *= 8*(2*(s-3)+3*(npos+j))+1;
        return x;
    }
    assert(z<=2);
    Z x=0;
    if (o) x = 24*o*aux(key,mask,npos,z,o-1);
    for (U q=mask;q;q&=q-1) {
        int v=first(q), count=mult[v];
        U mask2=remove_mark(mask,v);
        K key2=key-stride[v];
        if (v>1) { mask2=add_mark(mask2,v-1); key2+=stride[v-1]; }
        x += (8*count*(2*v+3))*aux(key2,mask2,npos-(v==1),z-1,o+(v==1));
        if (v>1) --mult[v-1];
        ++mult[v];
    }
    return x;
}

void evaluate(K key, U mask, int n) {
    int w=first(mask);  // pivot degree d=w+1
    Z val=0;
    if (n==1) val=single[s];
    else {
        K rk=key-stride[w];
        U rm=remove_mark(mask,w);
        for (U q=rm;q;q&=q-1) {
            int v=first(q);
            val += (8*mult[v]*(2*v+3))*row.at(rk-stride[v]+stride[w+v]);
        }
        for (int a=0;2*a<=w-1;++a) {
            int b=w-1-a;
            K k=rk;
            U m=rm;
            if (a>=2) { m=add_mark(m,a-1); k+=stride[a-1]; }
            if (b>=2) { m=add_mark(m,b-1); k+=stride[b-1]; }
            val += (a==b ? 4 : 8)*aux(k,m,n-1+(a>=2)+(b>=2),
                                       (a==0)+(b==0),(a==1)+(b==1));
            if (b>=2) --mult[b-1];
            if (a>=2) --mult[a-1];
        }
        ++mult[w];
    }
    if (w>=2) {
        // A_alpha = L M_alpha / prod m_i!, with the SAME L=30! for all
        // weights. This avoids large variable rescalings in the formal log.
        Z scale=L;
        for (U q=mask;q;q&=q-1) scale /= fact[mult[first(q)]];
        Z A=val*scale;
        dest.emplace(key,int(poly[s].size()));
        poly[s].push_back({key,A,A*(L*n)});
    }
    row.emplace(key,std::move(val));
}

void enumerate(int left,int hi,int lo,K k,U mask,int n) {
    for (int w=std::min(left,hi);w>=lo;--w) {
        if (left!=w && left-w<lo) continue;
        ++mult[w];
        if (left==w) evaluate(k+stride[w],mask|bit(w),n+1);
        else enumerate(left-w,w,lo,k+stride[w],mask|bit(w),n+1);
        --mult[w];
    }
}

Z gcdz(Z a,Z b) {
    while (b!=0) { Z r=a%b; a=std::move(b); b=std::move(r); }
    return a;
}
void printfrac(const char *label,const std::vector<int>& ds,Z x,Z den,int e) {
    Z t=gcdz(x,den);
    std::cout << label << " degrees";
    for (int d:ds) std::cout << ' ' << d;
    std::cout << " fraction " << x/t << '/' << den/t
              << " denominator_exponent " << e << std::endl;
}

void inspect(const Entry& ent) {
    int g=1+s/3;
    const K known12=3*stride[2]+3*stride[9];
    const K known21=5*stride[2]+stride[4]+2*stride[23];
    if (s!=60 && !(s==33 && ent.key==known12)) return;
    K k=ent.key;
    std::vector<int> ds;
    int vden=0;
    Z scale=L;
    for (int w=1;k && w<=60;++w) {
        int base=60/w+1, m=int(k%base);
        k/=base;
        scale/=fact[m];
        for (int j=0;j<m;++j) ds.push_back(w+1);
        vden+=m*vd[w+1];
    }
    assert(k==0 && !ds.empty());
    Z scaleH=scale*ds.size();
    assert(ent.H>0 && ent.H%scaleH==0);
    Z x=ent.H/scaleH, tmp=x;
    int e=vden;
    while (e && tmp%7==0) { tmp/=7; --e; }
    if (s==60) { ++checked; ++hist[std::min(8,e)]; }
    bool isw=(s==60 && ent.key==known21);
    bool maxexample=(s==60 && !printedmax && e==7);
    bool excess=(s==60 && !printedexcess && e>7);
    if (s==33 || isw || maxexample || excess) {
        Z den=Z(1) << (3*(2*g-2+int(ds.size())));
        for (int d:ds) den*=df[d];
        if (s==33) {
            assert(x*Z("6269502824868986486784000")==
                   den*Z("9528557906914107067681"));
            crosscheck=true;
        }
        if (isw) { printfrac("KNOWN21",ds,x,den,e); witness=true; }
        if (maxexample) { printfrac("FIRST_AT_7",ds,x,den,e); printedmax=true; }
        if (excess) { printfrac("EXCESS",ds,x,den,e); printedexcess=true; }
    }
}

int main() {
    auto start=std::chrono::steady_clock::now();
    fact[0]=df[0]=1;
    for (int j=1;j<=61;++j) {
        fact[j]=fact[j-1]*j; df[j]=df[j-1]*(2*j+1);
        vd[j]=vd[j-1];
        for (int t=2*j+1;t%7==0;t/=7) ++vd[j];
    }
    L=fact[30];
    K radix=1;
    for (int w=1;w<=60;++w) {
        stride[w]=radix;
        assert(radix<=(~K(0))/(60/w+1));
        radix*=60/w+1;
    }
    prevrow.emplace(0,1);
    Z pow24=24;
    for (s=3;s<=60;s+=3) {
        int g=1+s/3;
        pow24*=24;
        Z num=df[s+1] << (3*(2*g-1)), den=pow24*fact[g];
        assert(num%den==0);
        single[s]=num/den;
        row.clear(); dest.clear();
        // Descending lexicographic order: every merge has already appeared.
        enumerate(s,s,s==60?2:1,0,0,0);
        prevrow.swap(row);
        row.clear();
        // E counts marks. (E log A)*A=EA gives H_alpha =
        // |alpha| L C_alpha / prod m_i!, where C is the connected moment.
        for (int u=3;u<s;u+=3)
            for (const Entry& a:poly[u])
                for (const Entry& b:poly[s-u])
                    poly[s][dest.at(a.key+b.key)].H -= a.H*b.A;
        for (Entry& a:poly[s]) {
            assert(a.H%L==0);
            a.H/=L;
            inspect(a);
        }
        if (s%15==0 || s>=54)
            std::cout << "weight " << s << " restricted " << poly[s].size()
                      << " elapsed "
                      << std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()
                      << std::endl;
    }
    assert(crosscheck && witness && checked==134647);
    std::cout << "EXHAUSTED " << checked << " histogram 0..7,>=8:";
    for (int x:hist) std::cout << ' ' << x;
    std::cout << std::endl;
}
"""
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if cc is None:
    print("No local C++ compiler; need a Python-only implementation.")
else:
    with tempfile.TemporaryDirectory(dir=".") as d:
        exe = os.path.abspath(os.path.join(d, "dvv21"))
        build = subprocess.run([cc, "-O2", "-std=c++17", "-x", "c++", "-", "-o", exe],
                               input=source, text=True, capture_output=True)
        if build.returncode:
            print(build.stderr[:3000])
        else:
            subprocess.run([exe], check=True)
```
