```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="lis-gessel-")).resolve()
source = r'''
import ctypes as C
import ctypes.util
import atexit
from collections import Counter
from math import factorial, isqrt, comb
from time import monotonic

try:
    from gmpy2 import mpz
    backend = "gmpy2"
    def product(a, b):
        x = mpz.from_bytes(a, "little")
        y = x if a is b else mpz.from_bytes(b, "little")
        return (x*y).to_bytes(len(a)+len(b), "little")
except ImportError:
    lib = C.util.find_library("gmp")
    if lib:
        backend = "libgmp"
        gmp = C.CDLL(lib)
        V, S, I = C.c_void_p, C.c_size_t, C.c_int
        def fn(name, args, restype=None):
            f = getattr(gmp, "__gmpz_"+name)
            f.argtypes, f.restype = args, restype
            return f
        init = fn("init", [V])
        clear = fn("clear", [V])
        load = fn("import", [V,S,I,S,I,S,V])
        dump = fn("export", [V,V,I,S,I,S,V], V)
        times = fn("mul", [V,V,V])
        X, Y, Z = (C.create_string_buffer(64) for _ in range(3))
        for z in (X,Y,Z):
            init(z)
            atexit.register(clear,z)
        def product(a, b):
            load(X,len(a),-1,1,0,0,a)
            if a is b:
                times(Z,X,X)
            else:
                load(Y,len(b),-1,1,0,0,b)
                times(Z,X,Y)
            out = C.create_string_buffer(len(a)+len(b))
            dump(out,None,-1,1,0,0,Z)
            return out.raw
    else:
        backend = "python-int"
        def product(a, b):
            x = int.from_bytes(a, "little")
            y = x if a is b else int.from_bytes(b, "little")
            return (x*y).to_bytes(len(a)+len(b), "little")

def rows(N):
    start = monotonic()
    T = 2*N
    p = max(T+1, factorial(N).bit_length()+1)
    while any(p%i == 0 for i in range(2,isqrt(p)+1)):
        p += 1
    M = (1<<p)-1
    # All prime factors of M exceed T: the order of 2 at each is p.
    # Also M>N!, so the final nonnegative counts are recovered uniquely.
    w = (2*p+(T+1).bit_length()+7)//8
    def mul(a,b,L):
        out = [0]*L
        i = next((i for i in range(min(L,len(a))) if a[i]),L)
        j = next((j for j in range(min(L-i,len(b))) if b[j]),L)
        t = L-i-j
        if t <= 0:
            return out
        aa = b"".join(v.to_bytes(w,"little") for v in a[i:i+t])
        bb = aa if a is b else b"".join(v.to_bytes(w,"little") for v in b[j:j+t])
        raw = memoryview(product(aa,bb))
        for u in range(min(t,len(raw)//w)):
            v = int.from_bytes(raw[u*w:(u+1)*w],"little")
            v = (v&M)+(v>>p)
            v = (v&M)+(v>>p)
            out[i+j+u] = v if v<M else v-M
        return out

    e = [0]*(T+1)
    e[T] = pow(factorial(T),-1,M)
    for i in range(T,0,-1):
        e[i-1] = i*e[i]%M
    fs = [factorial(i) for i in range(N+1)]
    fsq = [v*v%M for v in fs]
    A = [[0]*(i+1) for i in range(N+1)]
    A[0][0] = 1

    # t=x^2; F_k=e^{-t}U_k(sqrt(t)). Store a=F_{k-1}-1, b=F_k-1.
    a = [(-v)%M if i%2 else v for i,v in enumerate(e)]
    b = mul(a,[v*v%M for v in e],T+1)
    assert a[0] == b[0] == 1
    a[0] = b[0] = 0
    for k in range(1,N+1):
        delta = [(b[i]-a[i])%M for i in range(N+1)]
        col = mul(e,delta,N+1)
        for n in range(k,N+1):
            A[n][k] = col[n]*fsq[n]%M
        if k == N:
            break

        # Jacobi's identity for the Gessel Toeplitz minors gives
        # F_{k+1}F_{k-1}=F_k^2+F_k(t F_k')'-t(F_k')^2.
        L = len(b)-1
        bp = [(i+1)*b[i+1]%M for i in range(L)]
        lap = [(i+1)*v%M for i,v in enumerate(bp)]
        bz = mul(b,[(b[i]+lap[i])%M for i in range(L)],L)
        sq = [0]+mul(bp,bp,L-1)
        h = [(2*b[i]+lap[i]-a[i]+bz[i]-sq[i])%M for i in range(L)]
        assert not any(h[:k+2])
        # h/(1+a) = h(1-a)(1+a^2)(1+a^4)... at this precision.
        power, s, sign = a, k, -1
        while s+k+2 < L:
            v = mul(h,power,L)
            h = [(x+sign*y)%M for x,y in zip(h,v)]
            s *= 2
            if s+k+2 < L:
                power = mul(power,power,L-k-2)
            sign = 1
        a,b = b,h

    for n in range(1,N+1):
        assert A[n][1] == A[n][n] == 1 and sum(A[n]) == fs[n]
        if n>=2:
            assert A[n][2] == comb(2*n,n)//(n+1)-1
            assert A[n][n-1] == (n-1)**2
    assert A[17][9] == 4142847526101
    print("Gessel rows through",N,"modulus bits",p,"seconds",round(monotonic()-start,2),flush=True)
    return A

def coeff(A,i,j,d):
    return sum(A[i][u]*A[j][d-u] for u in range(max(0,d-j),min(i,d)+1))

def scan(A,lo,hi):
    start = monotonic()
    best = None
    positions = Counter()
    count = zeros = pairs = 0
    for low in range(lo,hi+1,16):
        high = min(hi,low+15)
        bound = factorial(high-1)*factorial(high+1)
        w = (bound.bit_length()+7)//8
        assert (1<<(8*w)) > bound
        enc = {i:b"".join(v.to_bytes(w,"little") for v in A[i])
               for i in range(low-9,high+2)}
        # Along a fixed m+n the left product is the next right product.
        for total in range(2*low-8,2*high+1):
            first,last = max(low,(total+1)//2),min(high,(total+8)//2)
            if first>last:
                continue
            right = memoryview(product(enc[total-first],enc[first]))
            for n in range(first,last+1):
                m = total-n
                left = memoryview(product(enc[m-1],enc[n+1]))
                end = total-max(49,(m+1)//2)
                local = None
                for d in range(4,end+1):
                    sl = slice(w*d,w*(d+1))
                    l = int.from_bytes(left[sl],"little")
                    r = int.from_bytes(right[sl],"little")
                    assert r>0
                    diff = l-r
                    if diff<0:
                        lc,rc = coeff(A,m-1,n+1,d),coeff(A,m,n,d)
                        assert (lc,rc)==(l,r)
                        print("NEGATIVE (m,n,d)",(m,n,d),"left",lc,"right",rc,"D",lc-rc,flush=True)
                        return
                    zeros += diff==0
                    # An upward-rounded threshold only rejects ratios that
                    # cannot improve the minimum. Final comparisons are exact.
                    if local is None or (diff<<40)<=cut*r:
                        if local is None or diff*local[1]<local[0]*r:
                            local = diff,r,d
                            cut = ((diff<<40)+r-1)//r
                diff,r,d = local
                positions["d=4" if d==4 else "upper endpoint" if d==end else "intermediate"] += 1
                if best is None or diff*best[1]<best[0]*r:
                    best = diff,r,(m,n,d)
                count += end-3
                pairs += 1
                right = left
        print("completed n",lo,"through",high,"pairs",pairs,"coefficients",count,
              "zeros",zeros,"negative",0,flush=True)
    diff,r,(m,n,d) = best
    assert r == coeff(A,m,n,d) and diff+r == coeff(A,m-1,n+1,d)
    print("minimum D/R at",(m,n,d),"approx",diff/r,
          "pair-minimum locations",dict(positions),"scan seconds",round(monotonic()-start,2),flush=True)
'''
(work/"experiment.py").write_text(source, encoding="ascii")
print("Reusable module:", work/"experiment.py", flush=True)
exec(compile(source,str(work/"experiment.py"),"exec"))
print("Multiplication backend:",backend,flush=True)
A = rows(257)
scan(A,193,256)
```
