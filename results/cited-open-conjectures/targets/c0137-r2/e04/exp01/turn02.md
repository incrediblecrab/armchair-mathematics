```python
import ctypes
import os
import shutil
import subprocess
import tempfile
import time

import sympy as sp

# Deterministic distinct-degree factorization at auxiliary odd primes.
# Frobenius is a linear map; its matrix avoids repeated polynomial powering.
src = r"""
#include <algorithm>
#include <cassert>
#include <vector>
using V = std::vector<int>;
static void trim(V &v) { while (!v.empty() && !v.back()) v.pop_back(); }

struct Field {
    int q;
    V inv;
    Field(int q): q(q), inv(q,1) {
        for(int i=2;i<q;i++) inv[i]=q-(q/i)*inv[q%i]%q;
    }
    V divide(V a, const V& b, bool quotient=false) {
        trim(a);
        int n=(int)a.size()-1, m=(int)b.size()-1;
        if(n<m) return quotient ? V{} : a;
        V out(quotient ? n-m+1 : 0);
        for(int k=n;k>=m;k--) {
            int c=(a[k]%q)*inv[b.back()]%q;
            if(quotient) out[k-m]=c;
            if(c) for(int j=0;j<m;j++) a[k-m+j]+=(q-c)*b[j];
        }
        if(quotient) return out;
        a.resize(m);
        for(int &c:a) c%=q;
        trim(a);
        return a;
    }
    V gcd(V a, V b) {
        trim(b);
        while(!b.empty()) {
            V r=divide(std::move(a),b);
            a=std::move(b); b=std::move(r);
        }
        return a;
    }
    V matrix(const V &f) {
        int n=f.size()-1;
        V M(n*n), row{1};
        for(int i=0;i<n;i++) {
            std::copy(row.begin(),row.end(),M.begin()+i*n);
            if(i+1<n) {
                V s(q,0);
                s.insert(s.end(),row.begin(),row.end());
                row=divide(std::move(s),f);
            }
        }
        return M;
    }
};
extern "C" int degrees(int q, int n, const int *coeff, int *out) {
    Field F(q);
    V f(coeff,coeff+n+1), df(n);
    for(int i=1;i<=n;i++) df[i-1]=(i%q)*f[i]%q;
    if(F.gcd(f,df).size()!=1) return -1;
    V h{0,1}, M;
    int count=0;
    for(int d=1;2*d<=n;d++) {
        if(M.empty()) M=F.matrix(f);
        V s(n);
        for(int i=0;i<(int)h.size();i++) if(h[i]) {
            const int *row=M.data()+i*n;
            for(int j=0;j<n;j++) s[j]+=h[i]*row[j];
        }
        for(int &v:s) v%=q;
        h=std::move(s);
        V delta=h;
        delta[1]=(delta[1]+q-1)%q;
        V g=F.gcd(f,std::move(delta));
        int k=g.size()-1;
        if(k) {
            assert(k%d==0);
            for(int i=0;i<k/d;i++) out[count++]=d;
            f=F.divide(f,g,true);
            n-=k;
            if(!n) break;
            h=F.divide(h,f);
            M.clear();
        }
    }
    if(n) out[count++]=n;
    return count;
}
"""

def trace_coeffs(p):
    # Ascending coefficients. First form ((2t+1)L_p+t)/t.
    a = [0]*(p+1)
    c = 1
    for j in range((p+1)//2):
        k = p-2*j
        a[k] += 2*c
        a[k-1] += c
        if k > 1:
            c, rem = divmod(-c*k*(k-1), (j+1)*(p-j-1))
            assert rem == 0
    a[0] += 1
    h = [0]*p
    h[-1] = a[-1]
    for i in range(p-1, 0, -1):
        h[i-1] = a[i] - h[i]
    assert h[0] == a[0] and h[-2:] == [-1, 2]
    return h

with tempfile.TemporaryDirectory() as tmp:
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc, "No native compiler available for the distinct-degree kernel"
    so = os.path.join(tmp, "ddf.so")
    subprocess.run([cc, "-O3", "-std=c++17", "-shared", "-fPIC",
                    "-x", "c++", "-", "-o", so],
                   input=src, text=True, check=True)
    fn = ctypes.CDLL(so).degrees
    I = ctypes.c_int
    fn.argtypes = [I, I, ctypes.POINTER(I), ctypes.POINTER(I)]
    fn.restype = I

    def ddf(h, q):
        n = len(h)-1
        a = (I*(n+1))(*(v % q for v in h))
        b = (I*n)()
        k = fn(q, n, a, b)
        if k < 0:
            return None
        ds = list(b[:k])
        assert sum(ds) == n
        return ds

    t = sp.Symbol("t")
    for p in (5, 7, 13, 31):
        h = trace_coeffs(p)
        for q in (3, 5, 7, 11, 13):
            f = sp.Poly.from_list(h[::-1], t, modulus=q)
            fs = f.factor_list()[1]
            expect = sorted(g.degree() for g,e in fs) if all(e==1 for g,e in fs) else None
            assert ddf(h,q) == expect
    print("DDF cross-check passed", flush=True)

    start = time.monotonic()
    settled, unresolved = [], {}
    witnesses = {241, 349, 503, 1009}
    ps = list(sp.primerange(241, 2001))
    order = [241, 349, 503, 1009] + [p for p in ps if p not in witnesses]
    for p in order:
        if time.monotonic()-start > 255:
            break
        h = trace_coeffs(p)
        n = p-1
        possible = (1 << (n+1)) - 1
        used = []
        for q in sp.primerange(3, 74):
            ds = ddf(h, q)
            if ds is None:
                continue
            mask = 1
            for d in ds:
                mask |= mask << d
            old = possible
            possible &= mask
            if old != possible:
                used.append((q, ds))
            if possible.bit_count() == 2:
                break
        if possible.bit_count() == 2:
            settled.append(p)
            if p in witnesses:
                print("CERT", p, used, flush=True)
        else:
            unresolved[p] = [d for d in range(1,n//2+1) if (possible>>d)&1]
            print("UNRESOLVED", p, unresolved[p], flush=True)
        if (len(settled)+len(unresolved)) % 25 == 0:
            print("progress", p, round(time.monotonic()-start,1), flush=True)
    print("IRREDUCIBLE TRACE:", sorted(settled))
    print("UNRESOLVED:", unresolved)
    print("FIRST UNTRIED:", next((p for p in ps if p not in settled and p not in unresolved), None))
```
