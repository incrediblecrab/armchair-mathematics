```python
import ctypes
import hashlib
import math
import os
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import numpy as np

# One Gaussian-product update:
# new[t] = old[t] + new[t-den] - old[t-num].
# Store exact integers in little-endian 32-bit limbs. Reciprocity supplies
# the few old coefficients beyond the previously computed midpoint.
src = r"""
#include <stdint.h>
#include <stddef.h>
#include <string.h>
int step(uint32_t *a, uint32_t *b, int deg, int nextdeg,
         int den, int num, int L) {
    int end = nextdeg / 2;
    size_t bytes = (size_t)L * sizeof(*a);
    for (int t = deg/2+1; t <= end; ++t) {
        uint32_t *x = a + (size_t)t*L;
        if (t <= deg) memcpy(x, a + (size_t)(deg-t)*L, bytes);
        else memset(x, 0, bytes);
    }
    int first = den < end+1 ? den : end+1;
    memcpy(b, a, (size_t)first*bytes);
    for (int t = first; t <= end; ++t) {
        const uint32_t *x = a + (size_t)t*L;
        const uint32_t *y = b + (size_t)(t-den)*L;
        const uint32_t *z = t >= num ? a + (size_t)(t-num)*L : NULL;
        uint32_t *out = b + (size_t)t*L;
        int64_t carry = 0;
        for (int j = 0; j < L; ++j) {
            int64_t v = (int64_t)x[j] + y[j] - (z ? z[j] : 0) + carry;
            out[j] = (uint32_t)v;
            carry = v >> 32;
        }
        if (carry != 0) return t+1;
    }
    return 0;
}
"""

def inspect(n, g):
    m = 5*n
    d, e, ell = 2*m-1, 3*m-1, m-1
    w = ell*(ell+1)
    T = (5*m*m-5*m+4)//2
    left = T-math.isqrt((5*m*m*(6*m+1))//12)
    S = T+ell
    U, P = [0]*d, [0]*e
    V = oldh = oldc = oldoldc = 0
    last_local_fail = -1
    local_band_failures = 0
    hmin = umin = pmin = None
    bad = []
    for t in range(S+1):
        h = g[t] - (g[t-1] if t else 0)
        c = h-oldh
        # r=t-1; the t=0 iteration includes the contribution +1 at r=-1.
        V += max(0, oldoldc-2*oldc+c)
        oldh, oldoldc, oldc = h, oldc, c
        U[t%d] += c
        P[t%e] += U[t%d]
        k = t-ell
        if k < 0:
            continue
        u, p = U[k%d], P[k%e]
        rhs = 2*h-w*V
        assert 2*d*u >= rhs, (n,k,u,rhs)
        if rhs <= 0:
            last_local_fail = k
            local_band_failures += (k >= left)
        if (k == 1 and p != -1) or (k != 1 and p < 0):
            bad.append((k,p))
        if k >= left:
            if hmin is None or h < hmin[0]: hmin = (h,k)
            if umin is None or u < umin[0]: umin = (u,k)
            if pmin is None or p < pmin[0]: pmin = (p,k)
    penalty = w*V
    margin = 2*hmin[0]-penalty
    last_fixed_fail = next((k for k in range(T,-1,-1)
                            if 2*(g[k+ell]-g[k+ell-1]) <= penalty), -1)
    fixed, local = last_fixed_fail+1, last_local_fail+1
    assert (fixed <= left) == (margin > 0)
    assert local <= fixed
    return (T,left,margin,fixed,local,local_band_failures,hmin,umin,pmin,
            V,penalty*10**6//(2*hmin[0]),bad)

assert sys.byteorder == "little"
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp)
    (path/"step.c").write_text(src)
    cc = next(s for s in ("cc","gcc","clang") if shutil.which(s))
    subprocess.run([cc,"-O3","-std=c99","-shared","-fPIC",str(path/"step.c"),
                    "-o",str(path/"step.so")], check=True)
    lib = ctypes.CDLL(str(path/"step.so"))
    step = lib.step
    step.argtypes = [ctypes.c_void_p]*2 + [ctypes.c_int]*5
    step.restype = ctypes.c_int
    A = np.array([[1]], dtype=np.uint32)
    height = width = deg = 0
    digest = hashlib.sha256()
    start = time.monotonic()
    print("n T I_left sign fixed_suffix_left local_suffix_left "
          "local_fail_count_in_I penalty_ppm argmin_h", flush=True)
    for n in range(1,81):
        m = 5*n
        total = math.comb(6*m,m)
        L = (total.bit_length()+31)//32
        old = A
        A = np.zeros((5*m*m//2+1,L), dtype=np.uint32)
        A[:deg//2+1,:old.shape[1]] = old[:deg//2+1]
        del old
        B = np.empty_like(A)
        # Grow the box by one row and five columns, five times per n.
        for _ in range(5):
            for direction in (0,1,1,1,1,1):
                if direction == 0:
                    height += 1
                    den = height
                else:
                    width += 1
                    den = width
                nextdeg = height*width
                err = step(A.ctypes.data,B.ctypes.data,deg,nextdeg,
                           den,height+width,L)
                assert err == 0, (n,height,width,err-1)
                A,B,deg = B,A,nextdeg
        del B
        g = [int.from_bytes(s,"little") for (s,) in
             struct.iter_unpack(f"{4*L}s",memoryview(A).cast("B"))]
        assert 2*sum(g)-(g[-1] if deg%2 == 0 else 0) == total
        T,left,M,F,J,nfail,hm,um,pm,V,ppm,bad = inspect(n,g)
        del g
        digest.update(f"{n}:{M}:{F}:{J}\n".encode())
        print(n,T,left,(M>0)-(M<0),F,J,nfail,ppm,hm[1],flush=True)
        if M <= 0:
            print("  failed band: margin, min(u,k), min(p,k) =",M,um,pm,
                  flush=True)
        elif n in (5,10,20,40,80):
            print("  exact margin =",M,flush=True)
        if bad:
            print("  CONJECTURE EXCEPTIONS (k,p_k):",bad,flush=True)
        if n%10 == 0:
            print("  elapsed seconds:",round(time.monotonic()-start,1),flush=True)
    print("sha256 of decimal n:margin:fixed_left:local_left rows:",digest.hexdigest())
```
