```python
from functools import cache
from math import comb, factorial
from time import monotonic

@cache
def boxes(n, h, m):
    if m == 0:
        return h**n
    if m > n:
        return 0
    return (h+m)*boxes(n-1,h,m) + boxes(n-1,h,m-1)

@cache
def eligible(u,v,c):
    out = [0]*(c+min(u,v)+1)
    for h in range(c+1):
        choices = boxes(c,0,h)
        if choices:
            for m in range(min(u,v)+1):
                out[h+m] += (choices*factorial(m)*boxes(u,h,m)*boxes(v,h,m))
    return tuple((k,t) for k,t in enumerate(out) if t)

def calculator(limit):
    # Thm 4.9: H(1) <= 2^(N-2) times the number of maximal chains.
    # At k blocks there are at most binom(k,2) ways to merge. Thus every
    # coefficient is < (limit!)^2, so exact evaluation packs all coefficients.
    width = ((factorial(limit)**2).bit_length()+7)//8
    s = 8*width
    base = 1 << s

    def H(a,b,c):
        if a == 1:
            a,c = 0,c+1
        if b == 1:
            b,c = 0,c+1
        return packed(min(a,b),max(a,b),c)

    @cache
    def packed(a,b,c):
        n = a+b+c
        if n == 1:
            return 1
        sums = [0]*n
        for i in range(a+1):
            for j in range(b+1):
                choose = comb(a,i)*comb(b,j)
                for k,t in eligible(a-i,b-j,c):
                    d = n-i-j-k
                    if d:
                        sums[d] += choose*t*H(i,j,k)
        # Multiply the quotient recurrence by base-1 before summing.
        z = (base-1) << (s*(n-1))
        if (n-1)%2:
            z = -z
        for d in range(1,n):
            v = sums[d]
            if v:
                term = (v << ((d+1)*s))-v
                z += term if d%2 else -term
        value, rem = divmod(z,base-1)
        assert not rem and value > 0
        return value

    def coefficients(a,b,c):
        n = a+b+c
        assert 2 <= n <= limit
        buf = H(a,b,c).to_bytes(width*(n-1),'little')
        p = tuple(int.from_bytes(buf[i:i+width],'little')
                  for i in range(0,len(buf),width))
        mu = sum((-1)**(a-j)*boxes(a,0,j)*factorial(c+j-1)*(c+j)**b
                 for j in range(a+1) if c+j)
        assert p[0] == mu and p == p[::-1] and min(p) > 0
        return p
    return coefficients

def sign(z):
    return (z>0)-(z<0)

def negative_witness(p):
    d = len(p)-1
    if d%2:
        q = [p[0]]
        for z in p[1:-1]:
            q.append(z-q[-1])
        assert q[-1] == p[-1]
    else:
        q = p
    h = (len(q)-1)//2
    start = sign(sum(q[::2])-sum(q[1::2]))
    if not start:
        return False

    @cache
    def at(m,k):
        while m%2 == 0 and k:
            m //= 2
            k -= 1
        v, shift = q[-1], 0
        for z in reversed(q[:-1]):
            shift += k
            v = (z << shift)-m*v
        return sign(v)

    depth = 4+max((max(0,z.bit_length()-q[0].bit_length())+i)//i
                  for i,z in enumerate(q) if i and z)
    for grid in (2,4,6):
        prev, count = start, 0
        for e in range(1,depth+1):
            g = max(0,grid-(e-1)//4)
            for m in range((2<<g)-1,(1<<g)-1,-1):
                now = at(m,e+g)
                if now:
                    count += now != prev
                    prev = now
            if count == h:
                return True
        if count+(prev != sign(q[0])) == h:
            return True
    return False

def sturm(p):
    from sympy import Poly, symbols, ZZ
    a = Poly.from_list(list(reversed(p)), symbols('x'), domain=ZZ).sqf_part()
    degree = a.degree()
    b = a.diff().primitive()[1]
    seq = [a,b]
    while b.degree() > 0:
        r = (-a.prem(b if b.LC()>0 else -b)).primitive()[1]
        assert not r.is_zero
        seq.append(r)
        a,b = b,r
    def variations(vals):
        signs = [1 if z>0 else -1 for z in vals if z]
        return sum(x!=y for x,y in zip(signs,signs[1:]))
    return (degree,variations(f.LC()*(-1)**f.degree() for f in seq),
            variations(f.TC() for f in seq))

def search():
    begin = monotonic()
    seen = set()
    small = calculator(32)
    assert small(2,5,0) == (31,1096,4921,4921,1096,31)
    groups = [
        ("K2,n 37..100",calculator(102),[(2,b,0) for b in range(37,101)]),
        *[(f"all N={n}",small,[(a,b,n-a-b) for a in range(2,n//2+1)
                               for b in range(a,n-a+1)]) for n in range(21,33)],
        ("large parameter contrasts",calculator(82),
         [(2,b,0) for b in ()] +
         [(a,a,c) for a in (14,18,22) for c in (0,1,6)] +
         [(a,b,c) for a,b in ((2,2),(3,3),(3,8)) for c in (30,50,70)] +
         [(a,b,c) for a in (2,4,6) for b in (30,50) for c in (0,4,12)])]
    for label,coeff,triples in groups:
        new = 0
        for t in triples:
            if t in seen or sum(t)<=20 or (t[0]==2 and t[2]==0 and t[1]<=36):
                continue
            if monotonic()-begin > 255:
                print("TIME CAP",label,"completed in group",new,
                      "total newly certified",len(seen),flush=True)
                return
            p = coeff(*t)
            d = len(p)-1
            if negative_witness(p):
                # Full degree distinct negative roots forces these exact
                # Sturm variations, since each variation lies in [0,d].
                cert = (d,d,0)
            else:
                cert = sturm(p)
                print("Sturm fallback",t,cert,flush=True)
            if t == (5,8,8) or cert[1]-cert[2] != cert[0]:
                print(t,"H ascending",p,"sf_degree,Vminus,Vzero",cert,flush=True)
            if cert[1]-cert[2] != cert[0]:
                print("COUNTEREXAMPLE",t,flush=True)
                return
            if cert[0] != d:
                print("REPEATED ROOTS",t,flush=True)
            new += 1
            seen.add(t)
        print(label,"new",new,"cumulative",len(seen),flush=True)
    print("NO COUNTEREXAMPLE; additional distinct triples",len(seen),flush=True)

search()
```
