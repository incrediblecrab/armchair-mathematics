```python
import ctypes as C
import ctypes.util
from collections import Counter
from math import comb, factorial, isqrt
from time import monotonic

# Self-contained: no files or state from earlier runs are needed.
def gmp_product():
    lib = C.CDLL(ctypes.util.find_library("gmp"))
    V, S, I = C.c_void_p, C.c_size_t, C.c_int
    def bind(name, args, restype=None):
        f = getattr(lib, "__gmpz_" + name)
        f.argtypes, f.restype = args, restype
        return f
    init = bind("init", [V])
    load = bind("import", [V,S,I,S,I,S,V])
    dump = bind("export", [V,V,I,S,I,S,V], V)
    mul = bind("mul", [V,V,V])
    X, Y, Z = (C.create_string_buffer(64) for _ in range(3))
    for z in (X,Y,Z):
        init(z)
    def product(a,b):
        load(X,len(a),-1,1,0,0,a)
        if a is b:
            mul(Z,X,X)
        else:
            load(Y,len(b),-1,1,0,0,b)
            mul(Z,X,Y)
        out = C.create_string_buffer(len(a)+len(b))
        dump(out,None,-1,1,0,0,Z)
        return out.raw
    return product

product = gmp_product()

def gessel_rows(N):
    start = monotonic()
    T = 2*N
    fs = [factorial(i) for i in range(N+1)]
    p = max(T+1,fs[N].bit_length()+1)
    while any(p%i == 0 for i in range(2,isqrt(p)+1)):
        p += 1
    M = (1<<p)-1
    # Every prime divisor of M has multiplicative order ord(2)=p,
    # hence exceeds T. All factorials through T are units modulo M.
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
    fsq = [v*v%M for v in fs]
    A = [[0]*(i+1) for i in range(N+1)]
    A[0][0] = 1

    # F_k(t)=exp(-t) U_k(sqrt(t)); a=F_{k-1}-1 and b=F_k-1.
    a = [(-v)%M if i%2 else v for i,v in enumerate(e)]
    b = mul(a,[v*v%M for v in e],T+1)
    assert a[0] == b[0] == 1
    a[0] = b[0] = 0
    for k in range(1,N+1):
        col = mul(e,[(b[i]-a[i])%M for i in range(N+1)],N+1)
        for n in range(k,N+1):
            A[n][k] = col[n]*fsq[n]%M
        if k%128==0:
            print("Gessel column",k,"seconds",round(monotonic()-start,2),flush=True)
        if k == N:
            break

        # Jacobi identity: F_{k+1}F_{k-1}=F_k^2+F_k(t F_k')'-t(F_k')^2.
        L = len(b)-1
        bp = [(i+1)*b[i+1]%M for i in range(L)]
        lap = [(i+1)*v%M for i,v in enumerate(bp)]
        bz = mul(b,[(b[i]+lap[i])%M for i in range(L)],L)
        sq = [0]+mul(bp,bp,L-1)
        h = [(2*b[i]+lap[i]-a[i]+bz[i]-sq[i])%M for i in range(L)]
        assert not any(h[:k+2])
        power, s, sign = a, k, -1
        while s+k+2 < L:
            v = mul(h,power,L)
            h = [(x+sign*y)%M for x,y in zip(h,v)]
            s *= 2
            if s+k+2 < L:
                power = mul(power,power,L-k-2)
            sign = 1
        a,b = b,h

    assert M>fs[N] and A[17][9]==4142847526101
    for n in range(1,N+1):
        assert A[n][1]==A[n][n]==1 and sum(A[n])==fs[n]
        if n>=2:
            assert A[n][2]==comb(2*n,n)//(n+1)-1
            assert A[n][n-1]==(n-1)**2
    print("Exact rows recovered through",N,"modulus bits",p,
          "seconds",round(monotonic()-start,2),flush=True)
    return A

def coeff(A,i,j,d):
    return sum(A[i][u]*A[j][d-u] for u in range(max(0,d-j),min(i,d)+1))

def scan(A):
    start = monotonic()
    minima = {}
    locations = Counter()
    pairs = count = zeros = tied = 0
    best = None
    for low in range(193,513,16):
        high = min(512,low+15)
        bound = factorial(high-1)*factorial(high+1)
        w = (bound.bit_length()+7)//8
        enc = {i:b"".join(v.to_bytes(w,"little") for v in A[i])
               for i in range(low-9,high+2)}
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
                    delta = l-r
                    if delta<0:
                        lc,rc = coeff(A,m-1,n+1,d),coeff(A,m,n,d)
                        assert (lc,rc)==(l,r)
                        print("NEGATIVE (m,n,d)",(m,n,d),"left",lc,"right",rc,
                              "difference",lc-rc,flush=True)
                        return
                    zeros += delta==0
                    # cut/2^40 rounds the current minimum UP, so no
                    # potentially smaller or equal ratio gets skipped.
                    if local is None or (delta<<40)<=cut*r:
                        cmp = -1 if local is None else delta*local[1]-local[0]*r
                        if cmp<0:
                            local = delta,r,d
                            mult = 1
                            cut = ((delta<<40)+r-1)//r
                        elif cmp==0:
                            mult += 1
                delta,r,d = local
                tied += mult>1
                locations["d=4" if d==4 else "upper endpoint" if d==end else "intermediate"] += 1
                minima[n,n-m] = delta,r
                if best is None or delta*best[1]<best[0]*r:
                    best = delta,r,(m,n,d)
                count += end-3
                pairs += 1
                right = left
        print("n=193..",high,"pairs",pairs,"coefficients",count,"zeros",zeros,
              "negative",0,"scan seconds",round(monotonic()-start,2),flush=True)
    assert pairs==len(minima)==320*9
    assert count==sum(n+m-max(49,(m+1)//2)-3 for n in range(193,513)
                      for m in range(n-8,n+1))
    by_n, by_gap = Counter(), Counter()
    for (n,g),(a,b) in minima.items():
        for key,stats in [((n-1,g),by_n),((n,g-1),by_gap)]:
            if key in minima:
                c,e = minima[key]
                z = a*e-b*c
                stats[(z>0)-(z<0)] += 1
    delta,r,(m,n,d) = best
    assert r==coeff(A,m,n,d) and delta+r==coeff(A,m-1,n+1,d)
    print("Pair-minimum locations",dict(locations),"pairs with ties",tied)
    print("Successive n, fixed gap: ratio change signs",dict(by_n))
    print("Successive gaps, fixed n: ratio change signs",dict(by_gap))
    print("Minimum D/R at",(m,n,d),"floor(10^18 D/R)",10**18*delta//r)

scan(gessel_rows(513))
```
