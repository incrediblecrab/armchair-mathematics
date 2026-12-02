```python
from functools import cache
from itertools import accumulate
from math import comb, factorial, gcd
from time import monotonic

@cache
def B(n, h, m):
    if not m:
        return h**n
    if m > n:
        return 0
    return (h+m)*B(n-1,h,m) + B(n-1,h,m-1)

@cache
def blocks(u, v, c):
    z = [0]*(c+min(u,v)+1)
    for h in range(c+1):
        s = B(c,0,h)
        if s:
            for m in range(min(u,v)+1):
                z[h+m] += s*factorial(m)*B(u,h,m)*B(v,h,m)
    return tuple((k,t) for k,t in enumerate(z) if t)

def H(a,b,c):
    if a == 1:
        a,c = 0,c+1
    if b == 1:
        b,c = 0,c+1
    return poly(min(a,b),max(a,b),c)

@cache
def poly(a,b,c):
    n = a+b+c
    if n == 1:
        return (1,)
    assert c or a*b
    v = [0]*(n+1)
    for i in range(a+1):
        for j in range(b+1):
            t0 = comb(a,i)*comb(b,j)
            for k,t in blocks(a-i,b-j,c):
                d = n-i-j-k
                if d:
                    w = t0*t if d%2 else -t0*t
                    for e,z in enumerate(H(i,j,k)):
                        wz = w*z
                        v[e] += wz
                        v[e+d+1] -= wz
    p = list(accumulate(v[:n]))
    assert p.pop() == -(-1)**(n-1)
    assert p == p[::-1] and min(p) > 0
    mu = sum((-1)**(a-s)*B(a,0,s)*factorial(c+s-1)*(c+s)**b
             for s in range(a+1) if c+s)
    assert p[0] == mu
    return tuple(p)

def sign(v):
    return (v > 0) - (v < 0)

def dyadic_sign(p, m, k):
    # Sign at -m/2**k by homogeneous integer Horner evaluation.
    while k and not (m & 1):
        m >>= 1
        k -= 1
    v = p[-1]
    shift = 0
    for j in range(len(p)-2,-1,-1):
        shift += k
        v = (p[j] << shift) - m*v
    return sign(v)

def full_negative(p):
    d = len(p)-1
    if d%2:
        q = [p[0]]
        for v in p[1:-1]:
            q.append(v-q[-1])
        assert q[-1] == p[-1]
    else:
        q = p
    h = (len(q)-1)//2
    assert q[0] and list(q) == list(reversed(q))
    at_one = sign(sum(q[::2])-sum(q[1::2]))
    if not at_one:
        return False
    # h sign changes in (-1,0) certify 2h distinct negative roots of q
    # by reciprocity. In odd degree the removed root -1 is additional.
    depth = 2+max(((abs(z).bit_length()-q[0].bit_length()+j)//j
                   for j,z in enumerate(q) if j and z), default=0)
    for grid in (2,4,6):
        prev, count = at_one, 0
        for e in range(1,depth+1):
            g = max(0, grid-max(0,(e-2)//3))
            for m in range((2<<g)-1,(1<<g)-1,-1):
                s = dyadic_sign(q,m,e+g)
                if s:
                    count += s != prev
                    prev = s
            if count == h:
                return True
        count += prev != sign(q[0])
        if count == h:
            return True
    return False

def primitive(p):
    g = gcd(*p)
    return [v//g for v in p] if g > 1 else list(p)

def sturm(p):
    from sympy import Poly, symbols, ZZ
    f = Poly.from_list(list(reversed(p)), symbols('x'), domain=ZZ).sqf_part()
    a = primitive(list(map(int,reversed(f.all_coeffs()))))
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a,b]
    while len(b) > 1:
        r = a[:]
        while len(r) >= len(b):
            shift = len(r)-len(b)
            g = gcd(r[-1],b[-1])
            t = (r[-1]//g)*sign(b[-1])
            scale = abs(b[-1])//g
            r = [scale*z for z in r]
            for j,z in enumerate(b):
                r[shift+j] -= t*z
            while r and not r[-1]:
                r.pop()
            r = primitive(r)
        assert r
        a,b = b,[-z for z in r]
        seq.append(b)
    def var(values):
        s = [sign(v) for v in values if v]
        return sum(u != v for u,v in zip(s,s[1:]))
    return (f.degree(),var(z[-1]*(-1)**(len(z)-1) for z in seq),
            var(z[0] for z in seq))

def search():
    start = monotonic()
    groups = [
        ("K2,n extension", [(2,n,0) for n in range(37,101)]
                           + [(2,n,0) for n in (112,128,144,160)]),
        ("clique-dominated", [(a,b,c) for c in (24,40,64)
                              for a,b in ((2,2),(3,3),(4,7))]),
        ("unbalanced with clique", [(a,b,c) for b in (16,28,40)
                                    for a in (2,3,5) for c in (2,8,16)]),
        ("balanced", [(a,a,c) for a in (11,14,17,20)
                      for c in (0,1,4,8)])]
    for n in range(21,37):
        groups.append((f"all N={n}", [(a,b,n-a-b) for a in range(2,n//2+1)
                                     for b in range(a,n-a+1)]))
    samples = {(2,37,0),(11,11,0),(2,2,24)}
    seen = set()
    for name,group in groups:
        count = 0
        for t in group:
            if t in seen or (t[:1] == (2,) and t[2] == 0 and t[1] <= 36):
                continue
            if monotonic()-start > 255:
                print("TIME CAP; fully certified additional triples:",len(seen),
                      "partial group:",name,count,flush=True)
                return
            p = H(*t)
            ok = full_negative(p)
            if not ok or t in samples:
                cert = sturm(p)
                print("triple",t,"degree, sf_degree, Vminus, Vzero",
                      (len(p)-1,*cert),"H ascending",p,flush=True)
                if cert[1]-cert[2] != cert[0]:
                    print("COUNTEREXAMPLE",t,flush=True)
                    return
                if cert[0] != len(p)-1:
                    print("REPEATED ROOTS",t,flush=True)
            count += 1
            seen.add(t)
        print(name,"additional certified",count,"cumulative",len(seen),flush=True)
    print("NO COUNTEREXAMPLE; additional triples",len(seen),flush=True)

assert H(2,5,0) == (31,1096,4921,4921,1096,31)
search()
```
