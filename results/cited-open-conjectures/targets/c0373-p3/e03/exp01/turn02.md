```python
from pathlib import Path
import pickle
import time

work = Path("/tmp/chen-growth-wfl7ere_")
src = r'''
import ctypes as ct
import ctypes.util
import pickle
import time
from math import factorial, gcd

lib = ct.CDLL(ctypes.util.find_library("gmp"))
vp, sz, si = ct.c_void_p, ct.c_size_t, ct.c_int
def bind(name, args, result=None):
    f = getattr(lib, "__gmpz_" + name)
    f.argtypes, f.restype = args, result
    return f
init = bind("init",[vp])
imp = bind("import",[vp,sz,si,sz,si,sz,vp])
exp = bind("export",[vp,vp,si,sz,si,sz,vp],vp)
times = bind("mul",[vp,vp,vp])
A,B,C = (ct.create_string_buffer(32) for _ in range(3))
for v in (A,B,C): init(v)

def extract(N, bits, dest):
    start = time.monotonic()
    M = (1 << bits)-1
    assert gcd(M,factorial(N)) == 1
    width = ((2*bits+(N+1).bit_length()+63)//64)*8

    def red(x):
        x = (x & M) + (x >> bits)
        x = (x & M) + (x >> bits)
        return x-M if x >= M else x

    def mul(a,b,length):
        if not length: return []
        same = a is b
        a = a[:length]
        b = a if same else b[:length]
        if min(len(a),len(b)) <= 4 or length <= 10:
            return [red(sum(a[i]*b[j-i] for i in range(max(0,j-len(b)+1),min(j+1,len(a)))))
                    for j in range(length)]
        def load(v, coeff):
            raw = b"".join(x.to_bytes(width,"little") for x in coeff)
            imp(v,len(raw),-1,1,0,0,raw)
        load(A,a)
        if not same: load(B,b)
        times(C,A,A if same else B)
        raw = ct.create_string_buffer(width*max(length,len(a)+len(b)-1))
        exp(raw,None,-1,1,0,0,C)
        data = memoryview(raw).cast("B")
        return [red(int.from_bytes(data[i:i+width],"little"))
                for i in range(0,length*width,width)]

    fac, ifac = [1], [1]
    for i in range(1,N+1):
        fac.append(fac[-1]*i % M)
        ifac.append(ifac[-1]*pow(i,-1,M) % M)
    fac2 = [red(x*x) for x in fac]
    f = [red(x*x) for x in ifac]

    # beta_k(t)=t^k h_k(t^2), h_0=1, h_1=F_1'/F_1.
    # Discrete Painleve II: z h_{k+1}=k h_k/(1-z^k h_k^2)-h_{k-1}.
    old = [1]+[0]*N
    h = []
    for j in range(N):
        h.append(((j+1)*f[j+1]-sum(f[i]*h[j-i] for i in range(1,j+1))) % M)
    squares = []
    for k in range(1,N+1):
        L = N-k+1
        c = mul(h,h,L)
        squares.append(c)
        u, s, power = h[:], k, c
        while s < L:
            delta = mul(power,u,L-s)
            u[s:] = [(x+y) % M for x,y in zip(u[s:],delta)]
            if 2*s < L: power = mul(power,power,L-2*s)
            s *= 2
        assert (k*u[0]-old[0]) % M == 0
        old,h = h,[(k*u[i]-old[i]) % M for i in range(1,L)]
    print("reflection coefficients:",N,bits,round(time.monotonic()-start,2),"seconds",flush=True)

    # T_k=F_{k-1}/F_k=(1-z^k h_k^2)T_{k+1}, T_{N+1}=1 mod z^{N+1}.
    # With v_k=(1-T_k)/z^k, P_{n,k}=(n!)^2 [z^{n-k}] v_k F_k.
    rows = [[0]*(n+2) for n in range(N+1)]
    F, v = ifac[:], []
    for k in range(N,0,-1):
        L = N-k+1
        c = squares.pop()
        v1 = c[:]
        for j,x in enumerate(v): v1[j+1] += x
        if L > k+1:
            delta = mul(c,v,L-k-1)
            for j,x in enumerate(delta,k+1): v1[j] -= x
        v = [x % M for x in v1]
        delta = mul(v,F,L)
        for n,x in enumerate(delta,k):
            rows[n][k] = red(fac2[n]*x)
            F[n] = (F[n]-x) % M
    assert F == [1]+[0]*N
    for n in range(1,N+1):
        assert rows[n][1] == rows[n][n] == 1
        assert sum(rows[n]) % M == fac[n]
        if n>=2: assert rows[n][n-1] == (n-1)**2 % M
    with dest.open("wb") as out: pickle.dump(rows,out,protocol=5)
    print("finished modulus:",bits,"seconds:",round(time.monotonic()-start,2),
          "output bytes:",dest.stat().st_size,flush=True)
    return rows
'''
(work/"modrows.py").write_text(src)
ns = {}
exec(src,ns)
with (work/"baseline.pickle").open("rb") as f:
    small = pickle.load(f)[0]
test = ns["extract"](80,127,work/"test127.pickle")
assert all([v % (2**127-1) for v in small[n]] == test[n] for n in range(1,81))
print("all 80 baseline rows agree, entry by entry",flush=True)
rows = ns["extract"](800,2203,work/"r2203.pickle")
print("800! bit length:",ns["factorial"](800).bit_length(),
      "800th row last four:",rows[800][-5:-1],flush=True)
```
