```python
import math
import shutil
import subprocess
import tempfile
from fractions import Fraction
from itertools import groupby
from pathlib import Path

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;

using U = uint64_t;
using W = __uint128_t;
constexpr U p = (U(1)<<61)-1;
using Poly = array<U,25>;
U invden[26];

U reduce(W x) {
    W t = (x & p) + (x >> 61);
    U s = U(t & p) + U(t >> 61);
    return s >= p ? s-p : s;
}
U power(U a, U e) {
    U v=1;
    while(e) {
        if(e&1) v=reduce(W(v)*a);
        a=reduce(W(a)*a);
        e>>=1;
    }
    return v;
}

struct Branch {
    int size, leaves;
    U code;
    Poly h;
};
vector<Branch> types;
int begin_size[13], end_size[13];
pair<int,int> by_leaves[13][13];

Poly append(const Poly& a, int deg, const Branch& b) {
    array<W,25> s{};
    for(int i=0;i<=deg;++i)
        for(int j=0;j<=b.size;++j)
            s[i+j]+=W(a[i])*b.h[j];
    Poly r{};
    for(int k=0;k<=deg+b.size;++k) r[k]=reduce(s[k]);
    return r;
}

// One open bit, then the children's codes, then one closing zero bit.
void build_types(int n,int rem,int first,int leaves,U code,const Poly& u,
                 vector<Branch>& out) {
    if(!rem) {
        Branch b{n,max(1,leaves),code<<1,{}};
        W s=0;
        for(int j=1;j<=n;++j) {
            s+=W(u[j-1])*invden[j];
            b.h[j]=u[j-1] ? p-u[j-1] : 0;
        }
        b.h[0]=reduce(s);
        out.push_back(b);
        return;
    }
    for(int i=first;i<int(types.size()) && types[i].size<=rem;++i) {
        const auto& b=types[i];
        build_types(n,rem-b.size,i,leaves+b.leaves,(code<<(2*b.size))|b.code,
                    append(u,n-1-rem,b),out);
    }
}

struct Row {
    int size, leaves, first;
    U prefix;
    array<U,13> moment;
};
vector<Row> rows;

// The last branch has size rem. Until it is chosen, a new branch
// must leave at least its own size available for the last branch.
void prefixes(int rem,int first,int leaves,U code,const Poly& u) {
    if(rem<=12 && first<end_size[rem]) {
        Row r{rem,leaves,max(first,begin_size[rem]),code,{}};
        for(int j=0;j<=rem;++j) {
            W s=0;
            for(int k=0;k<=24-rem;++k) s+=W(u[k])*invden[1+j+k];
            r.moment[j]=reduce(s);
        }
        rows.push_back(r);
    }
    for(int i=first;i<int(types.size()) && 2*types[i].size<=rem;++i) {
        const auto& b=types[i];
        prefixes(rem-b.size,i,leaves+b.leaves,(code<<(2*b.size))|b.code,
                 append(u,24-rem,b));
    }
}

pair<int,int> interval(const Row& r,int leaves) {
    int k=leaves-r.leaves;
    if(k<1 || k>r.size) return {0,0};
    auto g=by_leaves[r.size][k];
    return {max(g.first,r.first),g.second};
}
template<class Emit> void scan(int leaves,Emit emit) {
    for(const auto& r:rows) {
        auto [lo,hi]=interval(r,leaves);
        for(int i=lo;i<hi;++i) {
            const auto& b=types[i];
            W s=0;
            for(int j=0;j<=r.size;++j) s+=W(r.moment[j])*b.h[j];
            emit(reduce(s),r,b);
        }
    }
}

int main() {
    for(int j=1;j<=25;++j) {
        U d=p+1-(U(1)<<j);
        invden[j]=power(d,p-2);
        assert(reduce(W(d)*invden[j])==1);
    }
    Poly one{}; one[0]=1;
    int expected[]={0,1,1,2,4,9,20,48,115,286,719,1842,4766};
    for(int n=1;n<=12;++n) {
        vector<Branch> v;
        build_types(n,n-1,0,0,1,one,v);
        assert(int(v.size())==expected[n]);
        sort(v.begin(),v.end(),[](const Branch& a,const Branch& b){
            return a.leaves!=b.leaves ? a.leaves<b.leaves : a.code<b.code;
        });
        begin_size[n]=int(types.size());
        for(const auto& b:v) {
            auto& g=by_leaves[n][b.leaves];
            if(g.first==g.second) g.first=int(types.size());
            types.push_back(b);
            g.second=int(types.size());
        }
        end_size[n]=int(types.size());
    }

    prefixes(24,0,0,1,one);
    U total=0,total_distinct=0;
    for(int ell=2;ell<=24;++ell) {
        size_t count=0;
        for(const auto& r:rows) {
            auto [lo,hi]=interval(r,ell);
            if(hi>lo) count+=hi-lo;
        }
        vector<U> v;
        v.reserve(count);
        scan(ell,[&](U x,const Row&,const Branch&){v.push_back(x);});
        assert(v.size()==count && count>0);
        sort(v.begin(),v.end());
        set<U> tied;
        size_t repeats=0;
        for(size_t i=1;i<count;++i) {
            if(v[i]==v[i-1]) { ++repeats; tied.insert(v[i]); }
        }
        cout<<"BATCH "<<ell<<" "<<count<<" "<<count-repeats<<" "
            <<v.front()<<" "<<v.back()<<endl;
        if(!tied.empty()) {
            scan(ell,[&](U x,const Row& r,const Branch& b){
                if(tied.count(x))
                    cout<<"HIT "<<ell<<" "<<x<<" "
                        <<(((r.prefix<<(2*b.size))|b.code)<<1)<<"\n";
            });
        }
        total+=count;
        total_distinct+=count-repeats;
    }
    cout<<"TOTAL "<<total<<" "<<total_distinct<<endl;
    assert(total==104636890);
}
"""

with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d) / "tree25")
    compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if compiler is None:
        raise RuntimeError("No local C++ compiler for the enumeration kernel")
    subprocess.run([compiler, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=src, text=True, check=True)
    output = subprocess.check_output([exe], text=True)
print("BATCH columns: leaves, trees, distinct residues, minimum, maximum")
print(output, end="")

p = 2**61 - 1
w = [None] + [pow(1-2**j, -1, p) for j in range(1, 26)]
batches = {}
hits = []
for line in output.splitlines():
    tag, *fields = line.split()
    if tag == "BATCH":
        ell, n, distinct, low, high = map(int, fields)
        batches[ell] = n, distinct, low, high
    elif tag == "HIT":
        hits.append(tuple(map(int, fields)))

# Independent edge-subset formulas for the unique extreme-leaf trees.
path = [1]
for n in range(1, 26):
    path.append(sum((-1)**(j-1)*w[j]*path[n-j] for j in range(1, n+1)) % p)
star = sum((-1)**j*math.comb(24,j)*w[j+1]*pow(w[1],24-j,p)
           for j in range(25)) % p
assert batches[2] == (1, 1, path[25], path[25])
assert batches[24] == (1, 1, star, star)
print("Independent path and star checks:", path[25], star)

def exact_numerator(code):
    # For 0<=k<=300, [q^k]F is bounded by the unrestricted coloring
    # count C(324,24). Multiplying by D_25 increases the absolute bound
    # by at most 2^25. Thus balanced base-B digits recover D_25 F exactly.
    bound = 2**25 * math.comb(324, 24)
    B = 1 << (bound.bit_length()+2)
    den = [1-B**j for j in range(26)]
    bits = iter(bin(code)[2:])

    def node():
        u = [Fraction(1)]
        for bit in bits:
            if bit == "0":
                h = [-a for a in u]
                return [sum(a/den[j] for j,a in enumerate(u,1))] + h
            b = node()
            v = [Fraction(0)]*(len(u)+len(b)-1)
            for i,a in enumerate(u):
                for j,c in enumerate(b):
                    v[i+j] += a*c
            u = v
        raise ValueError("Unclosed node")

    assert code.bit_length() == 50 and next(bits) == "1"
    h = node()
    assert len(h) == 26 and next(bits, None) is None
    val = h[0]*math.prod(den[1:])
    assert val.denominator == 1
    v = val.numerator
    coeff = []
    for _ in range(301):
        c = (v+B//2) % B - B//2
        assert abs(c) <= bound
        coeff.append(c)
        v = (v-c)//B
    assert v == 0
    return tuple(coeff)

for (ell, residue), group in groupby(sorted(hits), key=lambda h: h[:2]):
    codes = [c for _,_,c in group]
    assert len(set(codes)) == len(codes)
    polynomials = {}
    for c in codes:
        f = exact_numerator(c)
        assert sum(a*pow(2,j,p) for j,a in enumerate(f)) % p == (
            residue*math.prod(1-2**j for j in range(1,26)) % p)
        if f in polynomials:
            print("COUNTEREXAMPLE: preorder codes (1=open, 0=close)",
                  bin(polynomials[f])[2:], bin(c)[2:])
            print("D25*F coefficients, ascending degree:", f)
        else:
            for g, other in polynomials.items():
                k = next(i for i in range(301) if f[i] != g[i])
                print("Resolved modular tie:", ell, residue, other, c,
                      "degree", k, "coefficients", g[k], f[k])
            polynomials[f] = c
```
