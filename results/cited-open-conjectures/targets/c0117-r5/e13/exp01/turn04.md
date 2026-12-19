```python
import ctypes as C
import ctypes.util
import time
from functools import lru_cache
from math import comb, factorial

start = time.monotonic()
lo, hi = 449, 512
deadline = start + 280

def rows(N):
    # Gessel's determinant F_k(t) has coefficients U_k(n)/(n!)^2.
    # For H_k=exp(-t)F_k, adjacent minors give
    # H_k(t H_k')'-t(H_k')^2 = H_{k-1}H_{k+1}-H_k^2.
    fac = [factorial(i) for i in range(N+1)]
    h = [[1]+[0]*N for _ in range(N+1)]
    h[0] = [(-1)**i*v for i,v in enumerate(fac)]
    A = [[1]]
    b = [1]
    for n in range(1,N+1):
        r = n-1
        b2 = [x*x for x in b]
        corr = [0]+[(b[i]-b[i-1])**2 for i in range(1,(n-1)//2+1)]
        for k in range(1,n):
            a,c,e = h[k-1:k+2]
            v = a[r]+e[r]-2*c[r]
            v += sum(b2[i]*e[i]*a[r-i] for i in range(k+2,r-k+1))
            v -= 2*sum(b2[i]*c[i]*c[r-i] for i in range(k+1,(r-1)//2+1))
            if r%2 == 0 and r//2 > k:
                v -= b2[r//2]*c[r//2]**2
            v -= sum(corr[i]*c[i]*c[n-i] for i in range(k+1,(n-1)//2+1))
            c[n] = v
        b = [1]+[x+y for x,y in zip(b,b[1:])]+[1]
        weight = [x*x*fac[n-i] for i,x in enumerate(b)]
        row, prev = [0], 0
        for k in range(1,n+1):
            hk = h[k]
            u = fac[n]+sum(weight[i]*hk[i] for i in range(k+1,n+1))
            row.append(u-prev)
            prev = u
        assert min(row[1:]) > 0 and row[1] == row[-1] == 1
        assert sum(row) == fac[n]
        if n >= 2:
            assert row[2] == comb(2*n,n)//(n+1)-1 and row[-2] == (n-1)**2
        A.append(row)
    return A

def W(n,t):
    return sum((-1)**(t-l)*factorial(l)*comb(n,l)**2*comb(2*n-2*l-1,t-l)
               for l in range(t+1))

def coeff(a,b,d):
    return sum(a[i]*b[d-i] for i in range(max(0,d-len(b)+1),min(d,len(a)-1)+1))

libpath = C.util.find_library("gmp")
if libpath:
    lib = C.CDLL(libpath)
    class Struct(C.Structure):
        _fields_ = [("alloc",C.c_int),("size",C.c_int),("limbs",C.c_void_p)]
    P = C.POINTER(Struct)
    def bind(name, args, restype=None):
        fn = getattr(lib,"__gmpz_"+name)
        fn.argtypes, fn.restype = args, restype
        return fn
    init, clear = bind("init",[P]), bind("clear",[P])
    imp = bind("import",[P,C.c_size_t,C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.c_void_p])
    mul,add,sub,band = (bind(n,[P,P,P]) for n in ("mul","add","sub","and"))
    cmpz,cnt = bind("cmp",[P,P],C.c_int),bind("popcount",[P],C.c_ulong)
    class Big:
        __slots__ = ("p",)
        def __init__(self):
            self.p = C.pointer(Struct())
            init(self.p)
        def __del__(self):
            clear(self.p)
        def __mul__(self,other):
            z = Big()
            mul(z.p,self.p,other.p)
            return z
    def unpack(b):
        z = Big()
        imp(z.p,len(b),-1,1,0,0,b)
        return z
    delta, tmp = Big(), Big()
    def signs(left,right,G,Gminus):
        sub(delta.p,left.p,right.p)
        add(tmp.p,G.p,delta.p)
        band(tmp.p,tmp.p,G.p)
        if cmpz(tmp.p,G.p):
            return -1
        add(tmp.p,Gminus.p,delta.p)
        band(tmp.p,tmp.p,G.p)
        return cnt(tmp.p)
else:
    def unpack(b):
        return int.from_bytes(b,"little")
    def signs(left,right,G,Gminus):
        delta = left-right
        return -1 if ((G+delta)&G)!=G else ((Gminus+delta)&G).bit_count()

A = rows(hi+1)
assert A[17][9] == 4142847526101
for n in (448,449,480,512,513):
    for t in (2,8,24,49,64):
        assert A[n][n-t] == W(n,t)
print("rows through 513; elapsed",round(time.monotonic()-start,2),flush=True)

@lru_cache(None)
def radix(S):
    w = ((2*factorial(S)).bit_length()+7)//8
    G = unpack((bytes(w-1)+b"\x80")*(S+1))
    Gminus = unpack((b"\xff"*(w-1)+b"\x7f")*(S+1))
    return w,G,Gminus

@lru_cache(None)
def packed(i,w):
    return unpack(b"".join(x.to_bytes(w,"little") for x in A[i]))

def run():
    prev = {}
    pairs, degrees, positives = 57472, 32571648, 32341760
    for n in range(lo,hi+1):
        if (n-lo)%8 == 0:
            packed.cache_clear()
        nxt = {}
        for m in range(97,n+1):
            s = m+n
            w,G,Gminus = radix((s+31)//32*32)
            right = prev.pop(s,None)
            if right is None:
                right = packed(m,w)*packed(n,w)
            left = packed(m-1,w)*packed(n+1,w)
            p = signs(left,right,G,Gminus)
            if p < 0:
                for d in range(s+1):
                    l = coeff(A[m-1],A[n+1],d)
                    r = coeff(A[m],A[n],d)
                    if l < r:
                        print("HIT m,n,d,left,right:",m,n,d,l,r,flush=True)
                        print("last fully checked n",n-1,flush=True)
                        return
                raise ArithmeticError("packed sign disagrees with direct convolution")
            if p != s-3:
                print("additional zero degrees at",m,n,
                      [d for d in range(3,s) if coeff(A[m-1],A[n+1],d)==coeff(A[m],A[n],d)],
                      flush=True)
            pairs += 1
            degrees += s+1
            positives += p
            if m > 97:
                nxt[s] = left
        prev = nxt
        done = n==hi or time.monotonic() >= deadline
        if n==lo or n%4==0 or done:
            print("through n; cumulative pairs,degrees,positive,zero,negative; elapsed:",
                  n,pairs,degrees,positives,degrees-positives,0,
                  round(time.monotonic()-start,2),flush=True)
        if done:
            assert pairs == sum(j-96 for j in range(193,n+1))
            assert degrees == sum((j-96)*(3*j+99)//2 for j in range(193,n+1))
            for h in (1,49):
                d = 2*n-h
                l = coeff(A[n-1],A[n+1],d)
                r = coeff(A[n],A[n],d)
                print("diagonal m,n,d,left,right,floor(10^9 D/R):",
                      n,n,d,l,r,10**9*(l-r)//r,flush=True)
            return

run()
```
