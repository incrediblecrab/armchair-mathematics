```python
import ctypes
import os
import shutil
import subprocess
import tempfile
import time
import sympy as s
from sympy.polys import galoistools as gf

# Exact distinct-degree factorization; the optional native loop uses only
# small prime fields. Every unreduced coefficient is below 2*n*q*q.
native = r"""
#include <algorithm>
#include <vector>
using P = std::vector<unsigned>;
template<unsigned q> struct Field {
    void trim(P& a) { while (!a.empty() && !a.back()) a.pop_back(); }
    unsigned inv(unsigned a) {
        unsigned b=1; while (a*b%q != 1) ++b; return b;
    }
    void monic(P& a) {
        unsigned u=inv(a.back());
        if (u!=1) for (auto& v:a) v=v*u%q;
    }
    P divide(P a, const P& b, P* quotient=nullptr) {
        int m=int(b.size())-1, n=int(a.size())-1;
        unsigned u=inv(b.back());
        if (quotient) quotient->assign(std::max(0,n-m+1),0);
        for (int i=n;i>=m;--i) {
            unsigned k=a[i]%q*u%q;
            if (quotient) (*quotient)[i-m]=k;
            if (k) for (int j=0;j<m;++j) a[i-m+j]+=(q-k)*b[j];
        }
        if (n>=m) a.resize(m);
        for (auto& v:a) v%=q;
        trim(a); return a;
    }
    P gcd(P a,P b) {
        while (!b.empty()) { P r=divide(std::move(a),b); a.swap(b); b.swap(r); }
        monic(a); return a;
    }
    P mul(const P& a,const P& b,const P& f) {
        if (a.empty() || b.empty()) return {};
        P c(a.size()+b.size()-1);
        for (unsigned i=0;i<a.size();++i)
            if (a[i]) for (unsigned j=0;j<b.size();++j) c[i+j]+=a[i]*b[j];
        return divide(std::move(c),f);
    }
    int degrees(const int* c,int n,int* out) {
        P f(c,c+n+1), deriv(n);
        monic(f);
        for (int i=1;i<=n;++i) deriv[i-1]=i*f[i]%q;
        trim(deriv);
        if (gcd(f,deriv).size()>1) return -1;
        P h={0,1};
        int count=0;
        for (int d=1;2*d<int(f.size());++d) {
            P old=h;
            for (int bit=30-__builtin_clz(q);bit>=0;--bit) {
                h=mul(h,h,f);
                if ((q>>bit)&1) h=mul(h,old,f);
            }
            P v=h; if(v.size()<2) v.resize(2);
            v[1]=(v[1]+q-1)%q; trim(v);
            P g=gcd(f,v);
            int k=int(g.size())-1;
            if (!k) continue;
            if (k%d) return -2;
            for (int j=0;j<k;j+=d) out[count++]=d;
            P next;
            if (!divide(f,g,&next).empty()) return -2;
            f.swap(next); h=divide(h,f);
        }
        if (f.size()>1) out[count++]=int(f.size())-1;
        return count;
    }
};
extern "C" int degrees(int q,const int* c,int n,int* out) {
    #define CASE(Q) case Q: return Field<Q>().degrees(c,n,out)
    switch(q) { CASE(3);CASE(5);CASE(7);CASE(11);CASE(13);CASE(17);
                CASE(19);CASE(23);CASE(29);CASE(31);CASE(37);CASE(41);CASE(43); }
    return -2;
}
"""

def trace_coeffs(p):
    # D_p(T) has coefficient (-1)^j * p/(p-j) * binom(p-j,j) at T^(p-2j).
    a = [0]*(p+2)
    c = 1
    for j in range((p+1)//2):
        i = p-2*j
        a[i+1] += 2*c
        a[i] -= c
        if i > 1:
            c, r = divmod(-c*i*(i-1), (j+1)*(p-j-1))
            assert r == 0
    a[1] -= 1
    g = [0]*p
    for i in range(p+1, 1, -1):
        g[i-2] = a[i]
        a[i-1] += g[i-2]
    assert a[:2] == [0, 0] and g[-1] == 2
    return g

def reference(c, q):
    K = s.ZZ
    f = gf.gf_monic([K(v % q) for v in reversed(c)], q, K)[1]
    if len(gf.gf_gcd(f, gf.gf_diff(f, q, K), q, K)) > 1:
        return None
    return [d for block, d in gf.gf_ddf_zassenhaus(f, q, K)
            for _ in range((len(block)-1)//d)]

deadline = time.monotonic() + 255
with tempfile.TemporaryDirectory() as tmp:
    compiler = shutil.which("c++")
    degs = reference
    if compiler:
        library = os.path.join(tmp, "ddf.so")
        build = subprocess.run([compiler, "-std=c++14", "-O3", "-shared", "-fPIC",
                                "-x", "c++", "-", "-o", library],
                               input=native, text=True, capture_output=True)
        if build.returncode == 0:
            fn = ctypes.CDLL(library).degrees
            I = ctypes.c_int
            fn.argtypes = [I, ctypes.POINTER(I), I, ctypes.POINTER(I)]
            fn.restype = I
            def degs(c, q):
                n = len(c)-1
                assert 2*n*q*q < 2**32
                inp = (I*(n+1))(*(v % q for v in c))
                out = (I*n)()
                k = fn(q, inp, n, out)
                if k == -1:
                    return None
                assert k > 0 and sum(out[:k]) == n
                return out[:k]
        else:
            print("native build unavailable:", build.stderr[:300], flush=True)

    for q in (3, 5, 7, 11):
        c = trace_coeffs(127)
        assert degs(c, q) == reference(c, q)
    print("degree engine:", "native" if degs is not reference else "SymPy", flush=True)

    certified = []
    for p in s.primerange(359, 1500):
        if time.monotonic() >= deadline:
            break
        c = trace_coeffs(p)
        n = len(c)-1
        possible = (1 << (n+1))-1
        witness = []
        for q in s.primerange(3, 44):
            ds = degs(c, q)
            if ds is None:
                continue
            bits = 1
            for d in ds:
                bits |= bits << d
            if possible & bits != possible:
                possible &= bits
                witness.append((q, ds))
            if possible == 1 + (1 << n):
                break
        if possible != 1 + (1 << n):
            print("NEEDS EXACT FACTORIZATION", p, "possible proper degrees",
                  [i for i in range(1, n//2+1) if (possible >> i) & 1], flush=True)
            break
        certified.append(p)
        if len(certified) in (1, 25, 50, 100):
            print("trace certificate", p, witness, flush=True)
    print("consecutive certified primes from 359:", len(certified),
          "last:", certified[-1] if certified else None, flush=True)
```
