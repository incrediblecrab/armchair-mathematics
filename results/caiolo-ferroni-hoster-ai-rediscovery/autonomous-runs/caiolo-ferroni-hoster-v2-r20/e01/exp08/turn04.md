```python
from math import comb, factorial
from time import monotonic
from sympy import Poly, Rational, Symbol, ZZ, primerange

# Close the finite gaps below the rank-dependent large-q certificates of turn 3.
cutoffs = [64,1024,128,512,512,128,256,1024,256,512,512,2048,256,2048,256,
           4096,2048,1024,1024,16384,1024,512,512,2048,512,4096,2048,2048,
           1024,2048,1024,16384]
qs = set()
for p in primerange(2, max(cutoffs)):
    q = int(p)
    while q < max(cutoffs):
        qs.add(q)
        q *= int(p)
qs = sorted(qs, reverse=True)

z = Symbol("z")
R = 48
width = (factorial(R).bit_length()+7)//8
bits = 8*width
H, row = [[1]], [1]
start = monotonic()
total = 0

def unpack(v):
    raw = v.to_bytes(max(1,(v.bit_length()+7)//8),"little")
    return [int.from_bytes(raw[i:i+width],"little") for i in range(0,len(raw),width)]

def separators(coeffs):
    P = Poly.from_list(coeffs[::-1], z, domain=ZZ)
    iv = P.intervals(eps=Rational(1,2**18))
    if len(iv) != P.degree() or any(m != 1 or b >= 0 for (a,b),m in iv):
        return None
    d = P.degree()
    out = []
    for i, (((_,b),_), ((a,_),_)) in enumerate(zip(iv,iv[1:])):
        u = (a+b)/2
        p,t = int(u.p),int(u.q)
        weights = [p**j*t**(d-j) for j in range(d+1)]
        sign = (-1)**(d-i-1)
        out.append(([sign*w for w in weights], 3*sum(map(abs,weights))))
    return out

def passes(c,sep):
    return sep is not None and all(sum(v*w for v,w in zip(c,ws)) > err
                                   for ws,err in sep)

for r in range(1,R+1):
    row = [1]+[row[j-1]+(row[j] << (bits*j)) for j in range(1,r)]+[1]
    delta = [0]*(r+1)
    for j in range(2,r+1):
        for k,b in enumerate(H[r-j]):
            w = row[j]*b
            delta[k+1] += w
            delta[k+j] -= w
    h, v = [], 0
    for k in range(r):
        v += delta[k]
        h.append(v+(k==0))
    assert h == h[::-1]
    H.append(h)
    if r < 17:
        continue
    n,d = r-1,(r-1)//2
    gamma,G = [],[]
    for k in range(d+1):
        a = unpack(h[k])
        for j,b in enumerate(gamma):
            if len(a)<len(b):
                a.extend([0]*(len(b)-len(a)))
            m = comb(n-2*j,k-j)
            for i,v in enumerate(b):
                a[i] -= m*v
        while a and not a[-1]:
            a.pop()
        assert a[:k]==[0]*k and a[k]==comb(n-k,k) and min(a)>=0
        gamma.append(a)
        G.append(a[k:])
    mass = max(map(sum,G))
    assert G[0] == [1]
    prec = 192
    big = [[v<<prec for v in a] for a in G]
    sep = separators([a[0] for a in G])
    tested = updates = 0
    for q in qs:
        if q >= cutoffs[r-17]:
            continue
        # Each floored coefficient c_j encloses 2^prec G_j(1/q) in
        # [c_j,c_j+3]: omitted tail <1, sum of Horner roundoffs <2.
        L = 1+(prec+mass.bit_length())//(q.bit_length()-1)
        c = []
        for a in big:
            v = 0
            for b in reversed(a[:L]):
                v = b+v//q
            c.append(v)
        if not passes(c,sep):
            sep = separators(c)
            updates += 1
            if not passes(c,sep):
                # If the enclosures did not decide, specialize exactly.
                D = max(map(len,G))-1
                exact = [sum(b*q**(D-i) for i,b in enumerate(a)) for a in G]
                P = Poly.from_list(exact[::-1],z,domain=ZZ)
                sf = P.sqf_part()
                iv = sf.intervals(sup=0)
                if len(iv) != sf.degree():
                    print("DEFICIT r,q",r,q,"G(1/q,z) scaled coefficients",exact,
                          "square-free degree, negative root count",sf.degree(),len(iv),
                          flush=True)
                    raise SystemExit
                assert sf.degree()==d
                sep = separators(exact)
        tested += 1
    total += tested
    print("r",r,"all",tested,"prime powers below",cutoffs[r-17],
          "certified; separator updates",updates,"cumulative seconds",
          round(monotonic()-start,1), flush=True)
print("All finite gaps closed:",total,"(rank,field order) pairs;", 
      "with previous tails and low-rank result, ranks 1..48 clear for every prime power.")
```
