```python
import time
from functools import lru_cache
import numpy as np
import sympy as sp

start = time.monotonic()

@lru_cache(None)
def phi(n):
    if n == 1:
        return [-1, 1]
    N = int(sp.totient(n))
    a = [1] + [0]*N
    for d in sp.divisors(n):
        mu = sp.mobius(n//d)
        if mu == 1:
            for j in range(N,d-1,-1):
                a[j] -= a[j-d]
        elif mu == -1:
            for j in range(d,N+1):
                a[j] += a[j-d]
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
    parity = (np.asarray(a)&1).astype(np.uint8,copy=False)
    return int.from_bytes(np.packbits(parity,bitorder="little").tobytes(),"little")

def arr(v):
    raw = v.to_bytes((v.bit_length()+7)//8,"little")
    return np.unpackbits(np.frombuffer(raw,np.uint8),bitorder="little")[:v.bit_length()].astype("<u4")

def gd(a,b):
    while b:
        j = a.bit_length()-b.bit_length()
        if j<0:
            a,b = b,a
        else:
            a ^= b<<j
    return a

def div2(a,b):
    assert b
    q = 0
    while (j := a.bit_length()-b.bit_length()) >= 0:
        q ^= 1<<j
        a ^= b<<j
    return q,a

def primary(f):
    n = f.bit_length()-1
    w = 5 if n<12500 else 4
    mask = (1<<w)-1
    piv,tables,counts,ker = {},{},{},[]
    top = (f<<1) ^ (f if (f>>(n-1))&1 else 0)
    red = (0,f,top,top^f)
    v = 1
    for j in range(n):
        t = ((v^(1<<j))<<n) | (1<<j)
        while (i := t.bit_length()-1-n) >= 0:
            b = i//w
            if b in tables:
                t ^= tables[b][(t>>(n+w*b))&mask]
            elif i in piv:
                t ^= piv[i]
            else:
                piv[i] = t
                counts[b] = counts.get(b,0)+1
                if counts[b] == w:
                    shift = n+w*b
                    rows = [piv.pop(w*b+s) for s in range(w)]
                    T = [0]*(1<<w)
                    for k in range(1,len(T)):
                        y = rows[k.bit_length()-1]
                        T[k] = y ^ T[k ^ ((y>>shift)&mask)]
                    tables[b] = T
                break
        else:
            ker.append(t)
        v = (v<<2) ^ red[v>>(n-2)]
    del tables,piv
    parts = [f]
    for h in ker:
        if len(parts) == len(ker):
            break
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
    assert len(parts) == len(ker)
    return sorted(parts,key=int.bit_length)

def base(g):
    u = g
    while True:
        a = arr(u)
        if np.any(a[1::2]):
            deriv = a[1:].copy()
            deriv[1::2] = 0
            h,r = div2(u,gd(u,bits(deriv)))
            assert not r
            return h,(g.bit_length()-1)//(h.bit_length()-1)
        u = bits(a[::2])

def indivisible(R,h,e):
    if e == 1:
        return True
    b = arr(h).astype(np.int64)
    t = np.array(R,np.int64)%4
    d = len(b)-1
    for i in range(len(t)-1,d-1,-1):
        c = t[i]%4
        if c:
            t[i-d:i] -= c*b[:-1]
    return bool(np.any(t[:d]%4))

def conv(a,b):
    assert min(len(a),len(b))*int(a.max())*int(b.max()) < 2**32
    u,v = (int.from_bytes(z.astype("<u4",copy=False).tobytes(),"little") for z in (a,b))
    return np.frombuffer((u*v).to_bytes(4*(len(a)+len(b)-1),"little"),dtype="<u4")

def mul2(a,b):
    return bits(conv(arr(a),arr(b))) if a and b else 0

def inv2(a,m):
    a = div2(a,m)[1]
    b,s,t = m,1,0
    while a != 1:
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
    mod = 2
    while mod<M:
        diff = (F-conv(u,v)) & (2*mod-1)
        assert not np.any(diff & (mod-1))
        err = bits(diff//mod)
        du = div2(mul2(inv,div2(err,u0)[1]),u0)[1]
        dv,r = div2(err ^ mul2(du,v0),u0)
        assert not r and du.bit_length()<len(u) and dv.bit_length()<len(v)
        if du:
            u[:du.bit_length()] += mod*arr(du)
        if dv:
            v[:dv.bit_length()] += mod*arr(dv)
        mod *= 2
    assert np.array_equal(conv(u,v) & (M-1),F)
    return lift(v,parts[:-1],M)+[u]

def run(label,p,q):
    R,orders = strip(p,q)
    N,M = len(R)-1,256
    E,F = sum(R),sum(R[::2])-sum(R[1::2])
    assert R[-1]==1 and R[0]==2 and E>0 and F>0
    parts = primary(bits(R))
    meta = [base(g) for g in parts]
    bad = [(h.bit_length()-1,e) for h,e in meta if not indivisible(R,h,e)]
    lifts = lift(np.array([c%M for c in R],dtype="<u4"),parts,M)
    sig = [(len(g)-1,int(g[0]),int(g.sum())%M,
            (int(g[::2].sum())-int(g[1::2].sum()))%M) for g in lifts]
    targets = {(1,int(a),int(b)) for a in sp.divisors(E) for b in sp.divisors(F)
               if (a-b)%2==0}
    # A constant-1 divisor cannot contain the unique even-constant block.
    states = {(0,1,1,1)}
    for d,c,u,v in sig:
        if c&1:
            states |= {(j+d,i*c%M,a*u%M,b*v%M) for j,i,a,b in states}
    survivors = None
    for m in (2,4,8,16,32,64,128,256):
        target = {tuple(x%m for x in t) for t in targets}
        survivors = {d for d,c,u,v in states if 0<d<N and not d%2
                     and (c%m,u%m,v%m) in target}
        if not survivors:
            break
    verdict = "UNRESOLVED" if bad or survivors else "IRREDUCIBLE"
    print(label,(p,q),"deg",N,"Phi orders",orders,"endpoints",(E,F),
          "primary blocks",len(parts),"modulus",m,"survivors",sorted(survivors),
          "unlocked repeated blocks",bad,verdict,
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if bad or survivors:
        print("  signatures",sig,flush=True)

fixed = [(k,48*k+23,40*k+19) for k in range(21)
         if sp.isprime(48*k+23) and sp.isprime(40*k+19)]
twins = [(p,p+2) for p in sp.primerange(41,601) if sp.isprime(p+2)]
print("fixed k<=20",fixed,"twins 41<=p<=600",twins,flush=True)
todo = [(f"fixed k={k}",p,q) for k,p,q in fixed if k not in (0,1,3,10)]
todo += [("twin",p,q) for p,q in twins if p>269]
for label,p,q in todo:
    if time.monotonic()-start>235:
        break
    run(label,p,q)
```
