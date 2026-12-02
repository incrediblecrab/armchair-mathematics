```python
from math import comb, factorial, gcd
from fractions import Fraction
from functools import lru_cache
from time import monotonic

deadline = monotonic() + 255

def clock():
    if monotonic() > deadline:
        raise TimeoutError

def reduced(a, b):
    d = a+b
    m = d//2
    # Only the first half of the palindromic h* is needed.
    h = [0]*(m+1)
    for j in range(min(a,b)+1):
        g = comb(a,j)*comb(b,j)*comb(2*j,j)
        c = 1
        for k in range(m-j+1):
            h[j+k] += g*c
            c = c*(d-2*j-k)//(k+1)
    def mul(p,c):
        return [v+c*w for v,w in zip([0]+p,p+[0])]
    p = [1]
    for r in range(1,d+1):
        p = mul(p,2*r-1)
    T = [0]*(m+1)
    for k,hk in enumerate(h):
        if k%16 == 0:
            clock()
        # Terms k and d-k have equal coefficients in parity d.
        w = hk if 2*k == d else 2*hk
        T = [t+w*c for t,c in zip(T,p[d::-2])]
        if k < m:
            u = 2*(d-k)-1
            q = [0]*d
            q[-1] = p[-1]
            for r in range(d-1,0,-1):
                q[r-1] = p[r]-u*q[r]
            assert p[0] == u*q[0]
            p = mul(q,-2*k-1)
    assert sum(T) == factorial(d)<<d  # Q(1) = 2^d d! H(0)
    c = gcd(*T)
    return tuple((-1)**j*(v//c) for j,v in enumerate(T))

def evaluator(C):
    @lru_cache(maxsize=12)
    def scaled(q):
        if q == 1:
            return C
        k = q.bit_length()-1
        assert q == 1<<k
        return tuple(v<<(2*k*j) for j,v in enumerate(C))
    def sign(p,q):
        z,v = p*p,0
        for c in scaled(q):
            v = v*z+c
        return (v>0)-(v<0)
    return sign

def refine(box,fn):
    l,r,s = box
    if l == r:
        return box
    mid = (l+r)/2
    v = fn(mid.numerator,mid.denominator)
    if not v:
        return (mid,mid,0)
    return (mid,r,v) if v == s else (l,mid,s)

def test(n):
    A,B = reduced(n,n),reduced(n-1,n)
    if n == 5:
        print("n=5 primitive coefficients in y=x^2, descending:",A,B,flush=True)
    f = tuple(map(evaluator,(A,B)))
    if not A[-1] or not B[-1]:
        print("Unresolved central multiplicity",n,flush=True)
        return False

    for q in (1,2,4,8,16,32,64):
        hits = {}
        cnt = [0,0]
        prev = [fn(0,q) for fn in f]
        for k in range(1,(4*n+8)*q+1):
            if k%64 == 0:
                clock()
            for j,fn in enumerate(f):
                v = fn(k,q)
                if v == 0 or v*prev[j] < 0:
                    key = (k,k) if v == 0 else (k-1,k)
                    hits.setdefault(key,[]).append((j,prev[j]))
                    cnt[j] += 1
                prev[j] = v
            if cnt == [n,n-1]:
                break
        if cnt == [n,n-1]:
            break
    else:
        print("Unresolved sign-bracket counts",n,cnt,flush=True)
        return False

    # These distinct positive roots exhaust each degree in y. Thus both
    # are square-free and the derivative chains are Sturm chains by Rolle.
    def V0(C):
        signs = [v>0 for v in reversed(C) if v]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    assert (V0(A),V0(B)) == (n,n-1) and A[0]>0 and B[0]>0

    roots = []
    for (l,r),entries in sorted(hits.items(),key=lambda z:sum(z[0])):
        left,right = Fraction(l,q),Fraction(r,q)
        if len(entries) == 1:
            roots.append(((left,right),1<<entries[0][0]))
            continue
        a,b = [(left,right,s) for _,s in entries]
        for _ in range(180):
            if a[0]==a[1]==b[0]==b[1]:
                roots.append((a[:2],3))
                break
            if a[1]<=b[0]:
                roots.extend([(a[:2],1),(b[:2],2)])
                break
            if b[1]<=a[0]:
                roots.extend([(b[:2],2),(a[:2],1)])
                break
            a,b = refine(a,f[0]),refine(b,f[1])
        else:
            print("Unresolved common bracket",n,a,b,flush=True)
            return False

    ids = [m for _,m in roots]
    line = ids[::-1]+[2]+ids
    t = [j for j,m in enumerate(line) if m&1]
    s = [j for j,m in enumerate(line) if m&2]
    assert (len(t),len(s)) == (2*n,2*n-1)
    bad = [j+1 for j in range(len(s)) if not t[j]<=s[j]<=t[j+1]]
    strict = all(t[j]<s[j]<t[j+1] for j in range(len(s)))
    print("n",n,"rotated real counts",(len(t),len(s)),"strict",strict,flush=True)
    if bad:
        print("Order failure indices",bad,"positive x isolators",roots,
              "reduced coefficients",A,B,flush=True)
    return not bad

try:
    for n in [5,192,256]+list(range(101,128))+[160,320,384,512]+list(range(129,160)):
        if not test(n):
            break
except TimeoutError:
    print("Time budget reached during n =",n,"(not certified).",flush=True)
```
