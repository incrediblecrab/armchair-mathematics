```python
import time
from functools import lru_cache
import numpy as np
import sympy as sp

start = time.monotonic()
deadline = start + 276

@lru_cache(None)
def phi(n):
    if n == 1:
        return [-1, 1]
    N = int(sp.totient(n))
    a = [1] + [0]*N
    for d in sp.divisors(n):
        mu = sp.mobius(n//d)
        if mu == 1:
            for i in range(N,d-1,-1):
                a[i] -= a[i-d]
        elif mu == -1:
            for i in range(d,N+1):
                a[i] += a[i-d]
    return a

def divz(a,b):
    a = a[:]
    d = len(b)-1
    nz = [(j,c) for j,c in enumerate(b[:-1]) if c]
    q = [0]*max(0,len(a)-d)
    for i in reversed(range(len(q))):
        c = q[i] = a[i+d]
        if c:
            for j,t in nz:
                a[i+j] -= c*t
    return q,a[:d]

def strip(p,q):
    A,B = phi(33*p),phi(35*q)
    gap = abs(len(A)-len(B))
    assert gap
    S = [0]*max(len(A),len(B))
    for f in (A,B):
        for i,c in enumerate(f):
            S[i] += c
    R,orders = S,[]
    for d in sp.divisors(gap):
        folded = [sum(S[i::d]) for i in range(d)]
        h = phi(d)
        if not any(divz(folded,h)[1]):
            R,rem = divz(R,h)
            assert not any(rem)
            orders.append(d)
    return R,orders

def bits(a):
    a = (np.asarray(a)&1).astype(np.uint8,copy=False)
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def unpack(a,n):
    return np.unpackbits(np.frombuffer(a.to_bytes((n+7)//8,"little"),np.uint8),
                         bitorder="little")[:n]

def arr(a):
    return unpack(a,a.bit_length()).astype("<u4")

def div2(a,b):
    assert b
    q = 0
    while (j := a.bit_length()-b.bit_length()) >= 0:
        q ^= 1<<j
        a ^= b<<j
    return q,a

def gd(a,b):
    while b:
        j = a.bit_length()-b.bit_length()
        if j<0:
            a,b = b,a
        else:
            a ^= b<<j
    return a

def sq(a):
    v = np.zeros(2*a.bit_length(),np.uint8)
    v[::2] = unpack(a,a.bit_length())
    return bits(v)

def primary(f):
    n = f.bit_length()-1
    assert n%2==0
    l = n//2
    mask = (1<<l)-1
    # Row i of the high columns of the squaring map consists of the
    # even coefficients of (f_i+f_{i-1}Z+...+f_0 Z^i)/rev(f).
    invrev = unpack(div2(1<<(2*n-1),f)[0],n)[::-1]
    ae,ao = bits(invrev[::2]),bits(invrev[1::2])
    w = 5 if n<=52000 else 4
    tables = [None]*((l+w-1)//w)
    counts = [0]*len(tables)
    piv = [0]*l
    partial = {}
    even = odd = 0
    for i,c in enumerate(unpack(f,n+1)[:n]):
        if not i%128 and time.monotonic()>deadline:
            raise TimeoutError("row reduction")
        even,odd = ((odd<<1)&mask) ^ (ae if c else 0), even ^ (ao if c else 0)
        row = even ^ ((1<<(i-l)) if i>=l else 0)
        chain = i//(i&-i) if i else 0
        if 0<i<l:
            partial[chain] = partial.get(chain,0)^row
            continue
        t = row ^ partial.pop(chain,0)
        while t:
            j = t.bit_length()-1
            b = j//w
            T = tables[b]
            if T is not None:
                t ^= T[t>>(w*b)]
            elif piv[j]:
                t ^= piv[j]
            else:
                piv[j] = t
                counts[b] += 1
                if counts[b]==w:
                    s = w*b
                    T = [0]*(1<<w)
                    for k in range(1,len(T)):
                        y = piv[s+k.bit_length()-1]
                        T[k] = y ^ T[k^(y>>s)]
                    tables[b] = T
                    piv[s:s+w] = [0]*w
                break
    assert not partial
    for b,T in enumerate(tables):
        if T is not None:
            piv[w*b:w*b+w] = [T[1<<s] for s in range(w)]
    del tables,T
    free = [j for j,y in enumerate(piv) if not y]
    deps = []
    for j in free:
        t = 1<<j
        for i in range(j+1,l):
            if (piv[i]&t).bit_count()&1:
                t |= 1<<i
        deps.append(t)
    del piv
    parts = [f]
    for k in deps:
        h = k<<l
        a = unpack(div2(sq(h)^h,f)[1],n)
        low = np.zeros(l,np.uint8)
        for j in range(l-1,0,-1):
            if a[2*j]:
                low[j] = 1
                a[2*j] = 0
                a[j] ^= 1
        assert not a.any()
        h |= bits(low)
        assert not div2(sq(h)^h,f)[1]
        new = []
        for g in parts:
            u = gd(g,h)
            if u in (1,g):
                new.append(g)
            else:
                v,r = div2(g,u)
                assert not r
                new.extend((u,v))
        parts = new
    assert len(parts)==1+len(deps)
    return sorted(parts,key=int.bit_length)

def base(g):
    u = g
    while True:
        a = arr(u)
        if np.any(a[1::2]):
            t = a[1:].copy()
            t[1::2] = 0
            h,r = div2(u,gd(u,bits(t)))
            assert not r
            return h,(g.bit_length()-1)//(h.bit_length()-1)
        u = bits(a[::2])

def locked(R,h,e):
    if e==1:
        return True
    b = arr(h).astype(np.int64)
    t = np.array(R,np.int64)%4
    d = len(b)-1
    for i in range(len(t)-1,d-1,-1):
        if (c := t[i]%4):
            t[i-d:i] -= c*b[:-1]
    return bool(np.any(t[:d]%4))

def conv(a,b):
    bound = min(len(a),len(b))*int(a.max())*int(b.max())
    width = 4 if bound<2**32 else 8
    assert bound < 1<<(8*width)
    typ = "<u"+str(width)
    u,v = (int.from_bytes(z.astype(typ,copy=False).tobytes(),"little") for z in (a,b))
    return np.frombuffer((u*v).to_bytes(width*(len(a)+len(b)-1),"little"),
                         dtype=typ).astype("<u4",copy=False)

def mul2(a,b):
    return bits(conv(arr(a),arr(b))) if a and b else 0

def inv2(a,m):
    a = div2(a,m)[1]
    b,s,t = m,1,0
    while a!=1:
        assert a
        j = a.bit_length()-b.bit_length()
        if j<0:
            a,b,s,t,j = b,a,t,s,-j
        a ^= b<<j
        s ^= t<<j
    return div2(s,m)[1]

def lift(F,parts,M):
    if len(parts)==1:
        return [F]
    u0 = parts[-1]
    v0,r = div2(bits(F),u0)
    assert not r
    u,v = arr(u0),arr(v0)
    inv = inv2(v0,u0)
    m = 2
    while m<M:
        diff = (F-conv(u,v)) & (2*m-1)
        assert not np.any(diff & (m-1))
        err = bits(diff//m)
        du = div2(mul2(inv,div2(err,u0)[1]),u0)[1]
        dv,r = div2(err ^ mul2(du,v0),u0)
        assert not r and du.bit_length()<len(u) and dv.bit_length()<len(v)
        if du:
            u[:du.bit_length()] += m*arr(du)
        if dv:
            v[:dv.bit_length()] += m*arr(dv)
        m *= 2
    assert np.array_equal(conv(u,v) & (M-1),F)
    return lift(v,parts[:-1],M)+[u]

def run(label,p,q,show=False):
    R,orders = strip(p,q)
    N = len(R)-1
    E,F = sum(R),sum(R[::2])-sum(R[1::2])
    assert R[-1]==1 and R[0]==2 and E>0 and F>0
    parts = primary(bits(R))
    meta = [base(g) for g in parts]
    bad = [(h.bit_length()-1,e) for h,e in meta if not locked(R,h,e)]
    targets = [(int(s),int(t)) for s in sp.divisors(E) for t in sp.divisors(F)
               if (s-t)%2==0]
    for M in (256,1024):
        lifts = lift(np.array([c%M for c in R],dtype="<u4"),parts,M)
        sig = [(len(g)-1,int(g[0]),int(g.sum())%M,
                (int(g[::2].sum())-int(g[1::2].sum()))%M) for g in lifts]
        odd = [z for z in sig if z[1]&1]
        right = [z for z in odd if z[2]&z[3]&1][:len(odd)//2]
        left = odd[:]
        for z in right:
            left.remove(z)
        def states(fs):
            T = [(0,1,1,1)]
            for d,c,u,v in fs:
                T += [(a+d,b*c%M,s*u%M,t*v%M) for a,b,s,t in T]
            return T
        L,B = states(left),states(right)
        for m in ((4,8,16,32,64,128,256) if M==256 else (512,1024)):
            lookup = {}
            for d,c,u,v in L:
                lookup.setdefault((c%m,u%m,v%m),[]).append(d)
            survivors = set()
            for d,c,u,v in B:
                ic,iu,iv = (pow(b,-1,m) for b in (c,u,v))
                for s,t in targets:
                    for j in lookup.get((ic,s*iu%m,t*iv%m),()):
                        if 0<d+j<N and not (d+j)%2:
                            survivors.add(d+j)
            if not survivors:
                break
        if not survivors or bad:
            break
    print(label,(p,q),"N",N,"orders",orders,"R(1,-1)",(E,F),
          "blocks",len(parts),"mod",m,"survivors",sorted(survivors),"unlocked",bad,
          "IRREDUCIBLE" if not bad and not survivors else "UNRESOLVED",
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if show or bad or survivors:
        print("  (deg h,e,block at 0,1,-1 mod "+str(m)+")",
              [(h.bit_length()-1,e,c%m,u%m,v%m)
               for (h,e),(_,c,u,v) in zip(meta,sig)],flush=True)

fixed = [(k,48*k+23,40*k+19) for k in range(62,101)
         if sp.isprime(48*k+23) and sp.isprime(40*k+19)]
print("fixed simultaneous primes 62<=k<=100:",fixed,flush=True)
run("crosscheck",71,59)
for p in sp.primerange(3,41):
    if sp.isprime(p+2):
        run("small twin",p,p+2)
previous = None
try:
    for k,p,q in fixed:
        N = 20*(p-1)-4
        if N>85000:
            break
        if previous:
            cost,nlast = previous
            if time.monotonic()+1.25*cost*(N/nlast)**3 > deadline:
                break
        tick = time.monotonic()
        run("fixed k="+str(k),p,q,True)
        previous = time.monotonic()-tick,N
    for p in sp.primerange(1001,1601):
        if time.monotonic()+17>deadline:
            break
        if sp.isprime(p+2):
            run("twin",p,p+2)
except TimeoutError as e:
    print("time budget reached during",e,"at",(p,q) if q!=p+2 else p,
          "; no verdict from interrupted case",flush=True)
```
