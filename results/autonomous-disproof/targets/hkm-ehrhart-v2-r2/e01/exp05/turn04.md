```python
from math import comb, gcd
from fractions import Fraction as Q
from functools import lru_cache
from time import monotonic

def reduced(a, b):
    d = a+b
    h = [0]*(d+1)
    for j in range(min(a,b)+1):
        g = comb(a,j)*comb(b,j)*comb(2*j,j)
        for u in range(d-2*j+1):
            h[j+u] += g*comb(d-2*j,u)
    def mul(p,c):
        return [v+c*w for v,w in zip([0]+p,p+[0])]
    p = [1]
    for r in range(1,d+1):
        p = mul(p,2*r-1)
    T = [0]*(d+1)
    for k,c in enumerate(h):
        T = [v+c*w for v,w in zip(T,p)]
        if k<d:
            u = 2*(d-k)-1
            q = [0]*d
            q[-1] = p[-1]
            for r in range(d-1,0,-1):
                q[r-1] = p[r]-u*q[r]
            assert p[0] == u*q[0]
            p = mul(q,-2*k-1)
    assert not any(T[1-d%2::2])
    C = [(-1)**j*T[d-2*j] for j in range(d//2+1)]
    content = gcd(*C)
    return tuple(c//content for c in C)

def sign_evaluator(C):
    @lru_cache(None)
    def scaled(q):
        return tuple(c*q**(2*j) for j,c in enumerate(C))
    def sign(p,q):
        z, v = p*p, 0
        for c in scaled(q):
            v = v*z+c
        return (v>0)-(v<0)
    return sign

def refine(iv, sign):
    l,r,s = iv
    if l == r:
        return iv
    m = (l+r)/2
    v = sign(m.numerator,m.denominator)
    if v == 0:
        return (m,m,0)
    return (m,r,v) if v == s else (l,m,s)

def test(n):
    A,B = reduced(n,n),reduced(n-1,n)
    polys = (A,B)
    signs = tuple(map(sign_evaluator,polys))
    if not A[-1] or not B[-1]:
        print("Central multiplicity requires separate analysis:", n, flush=True)
        return False

    # Each sign-change bracket proves a distinct root. Exhausting the
    # degree certifies the square-free factorization (one block, exponent 1).
    for q in (1,2,4,8,16,32):
        hits = {}
        counts = [0,0]
        prev = [fn(0,q) for fn in signs]
        for k in range(1,(4*n+8)*q+1):
            for j,fn in enumerate(signs):
                v = fn(k,q)
                if v == 0 or v*prev[j] < 0:
                    key = (k,k) if v == 0 else (k-1,k)
                    hits.setdefault(key,[]).append((j,prev[j]))
                    counts[j] += 1
                prev[j] = v
            if counts == [n,n-1]:
                break
        if counts == [n,n-1]:
            break
    else:
        print("UNRESOLVED, not a counterexample:",n,"bracket counts",counts,flush=True)
        return False

    # Now that simple real-rootedness is certified, the derivative chain
    # p,p',...,p^(deg p) is a rational Sturm chain by strict Rolle
    # separation. Its endpoint signs need only the coefficients of p.
    def variation(seq):
        signs = [v>0 for v in seq if v]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    sturm = [(variation(C[::-1]),0) for C in polys]
    assert sturm == [(n,0),(n-1,0)]

    roots = []
    for (l,r),entries in sorted(hits.items(),key=lambda z:sum(z[0])):
        boxes = [(Q(l,q),Q(r,q),s) for j,s in entries]
        if len(entries)==1:
            roots.append((boxes[0][:2],1<<entries[0][0]))
            continue
        a,b = boxes
        for _ in range(128):
            if a[0]==a[1]==b[0]==b[1]:
                roots.append((a[:2],3))
                break
            if a[1]<=b[0]:
                roots.extend([(a[:2],1),(b[:2],2)])
                break
            if b[1]<=a[0]:
                roots.extend([(b[:2],2),(a[:2],1)])
                break
            a,b = refine(a,signs[0]),refine(b,signs[1])
        else:
            print("UNRESOLVED overlapping intervals",n,a,b,flush=True)
            return False

    masks = [m for iv,m in roots]
    line = masks[::-1]+[2]+masks
    t = [i for i,m in enumerate(line) if m&1]
    s = [i for i,m in enumerate(line) if m&2]
    assert (len(t),len(s)) == (2*n,2*n-1)
    bad = [j+1 for j in range(len(s)) if not t[j]<=s[j]<=t[j+1]]
    strict = all(t[j]<s[j]<t[j+1] for j in range(len(s)))
    print("n",n,"Sturm",sturm,"rotated real counts",(len(t),len(s)),
          "strict",strict,"failures",bad,flush=True)
    if bad:
        print("Positive x isolators (1=full,2=deleted,3=shared):",roots,
              "reduced coefficients, descending:",A,B,flush=True)
    return not bad

start = monotonic()
for n in [48,64,96,128]+[k for k in range(34,101) if k not in (48,64,96)]:
    if not test(n) or monotonic()-start>215:
        break
```
