```python
from functools import cache
from math import comb, factorial, gcd
from collections import Counter
import time
import numpy as np
import sympy as sp

start = time.monotonic()
R = 19
W = (factorial(R)*factorial(R+1)*2**R).bit_length()+3
G = 1 << W
Xshift = W*(R+1)
X = 1 << Xshift
mask = G-1

@cache
def S(n, k):
    if k < 0 or k > n:
        return 0
    if n == 0:
        return int(k == 0)
    return k*S(n-1, k)+S(n-1, k-1)

@cache
def F(n, k, l):
    # k new unlabelled nonempty blocks. Remaining vertices can be zero
    # or attach to any one of l already distinguished nonzero blocks.
    return sum(comb(n,h)*S(h,k)*(1+l*G)**(n-h) << (W*(h-k))
               for h in range(k,n+1))

@cache
def clique_factor(c, n):
    z = 1
    for i in range(c,c+n):
        z *= 1+i*G
    return z

def mob(kind, a, b, c):
    if kind == "overlap":
        return clique_factor(0,c)*clique_factor(c,a)*clique_factor(c,b)
    return clique_factor(0,c)*sum(S(a,h)*(-G)**(a-h)*clique_factor(c,h)*
                                   (1+(c+h)*G)**b for h in range(a+1))

@cache
def mixed(i, j, c, t):
    # t universal quotient blocks: l contain a core vertex; the other
    # t-l each pair a nonempty group on the left with one on the right.
    v = 0
    for l in range(max(0,t-min(i,j)),min(t,c)+1):
        u = t-l
        v += (F(c,l,0)*factorial(u)*F(i,u,l)*F(j,u,l)) << (W*u)
    return v

def H(kind, a, b, c):
    return calc(kind, min(a,b), max(a,b), c)

@cache
def calc(kind, a, b, c):
    n = a+b+c
    if n == 0:
        return 1
    sums = [0]*n
    atoms = 0
    for i in range(a+1):
        for j in range(b+1):
            tmax = c if kind == "overlap" else c+min(a-i,b-j)
            for t in range(min(tmax,n-i-j-1)+1):
                k = i+j+t
                if kind == "overlap":
                    w = F(c,t,0)*F(a,i,t)*F(b,j,t)
                else:
                    w = comb(a,i)*comb(b,j)*mixed(a-i,b-j,c,t)
                if w:
                    sums[k] += w*H(kind,i,j,t)
                    if k == n-1:
                        atoms += w
    edges = comb(c,2)+c*(a+b)+(comb(a,2)+comb(b,2) if kind == "overlap" else a*b)
    assert atoms == n+G*edges and sums[0] == 1
    h = (-X)**n
    for k,v in enumerate(sums):
        d = n-k
        # (1+X+...+X^d)*v via shifts and addition
        p = v
        for _ in range(d):
            p = (p << Xshift)+v
        h += p if d%2 else -p
    # Independent constant-coefficient check from the graph chromatic
    # polynomial: (-g)^n chi_graph(-1/g). Decode signed g digits.
    assert (h-mob(kind,a,b,c)) % X == 0
    return h

def gamma(kind, a, b, c):
    n = a+b+c
    h = H(kind,a,b,c)
    coeff = []
    for i in range(n):
        row = []
        for j in range(R+1):
            z = h & mask
            if z >= G//2:
                z -= G
            h = (h-z) >> W
            if j < n:
                row.append(z)
            else:
                assert not z
        coeff.append(row)
    assert h == 0 and coeff == coeff[::-1]
    result = []
    for i in range((n-1)//2+1):
        row = coeff[i][:]
        for j,r in enumerate(result):
            m = comb(n-1-2*j,i-j)
            row = [v-m*w for v,w in zip(row,r)]
        result.append(row)
    return result

def val(cs,z):
    v = 0
    for c in reversed(cs):
        v = v*z+c
    return v

def sturm(p):
    def trim(p):
        while p and not p[-1]:
            p.pop()
        return p
    p = trim(list(p))
    assert p
    seq = [p]
    q = [i*p[i] for i in range(1,len(p))]
    while q:
        seq.append(q)
        rem = p[:]
        while len(rem) >= len(q):
            a,b = rem[-1],q[-1]
            off = len(rem)-len(q)
            rem = [v*abs(b) for v in rem]
            for i,u in enumerate(q):
                rem[off+i] -= a*(1 if b>0 else -1)*u
            trim(rem)
            if rem:
                div = gcd(*rem)
                rem = [v//div for v in rem]
        p,q = q,[-v for v in rem]
    def var(vs):
        s = [v>0 for v in vs if v]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return (len(seq[0])-len(seq[-1]),
            var([p[-1]*(-1)**(len(p)-1) for p in seq]),
            var([p[0] for p in seq]),var([p[-1] for p in seq]))

def cut_proposal(cs):
    d = len(cs)-1
    rr = np.roots(np.array(cs[::-1],dtype=float)/float(max(map(abs,cs))))
    if max(abs(rr.imag)) < 1e-7 and max(rr.real) < 0:
        roots = sorted(rr.real)
        cuts = []
        for a,b in zip(roots,roots[1:]):
            scale = 1
            while (b-a)*scale < 5:
                scale *= 2
            cuts.append((int(round((a+b)*scale/2)),scale))
        if all(sum(v*p**j*q**(d-j) for j,v in enumerate(cs))*(-1)**(d-i)>0
               for i,(p,q) in enumerate(cuts,1)):
            return cuts
    t = sp.Symbol("t")
    p = sp.Poly.from_list(cs[::-1],t)
    ints = p.intervals(eps=sp.Rational(1,10**8))
    if len(ints)!=d or any(mult!=1 or right>=0 for (_,right),mult in ints):
        return None
    cuts = [(v[0][1]+w[0][0])/2 for v,w in zip(ints,ints[1:])]
    return [(int(t.p),int(t.q)) for t in cuts]

def shifted_positive(cs,s):
    cs = list(cs)
    # Taylor coefficients at s, with no division.
    for i in range(len(cs)-1):
        for j in range(len(cs)-2,i-1,-1):
            cs[j] += s*cs[j+1]
    return cs[0]>0 and min(cs)>=0

def certificate(rows):
    d = len(rows)-1
    e = max(j for r in rows for j,v in enumerate(r) if v)
    cs = [row[e] for row in rows]
    if not cs[0] or not cs[-1]:
        return ("degenerate limit",cs)
    cuts = cut_proposal(cs)
    if cuts is None:
        return ("unseparated limit",sturm(cs))
    tests = [rows[0],rows[-1]]
    for i,(p,q) in enumerate(cuts,1):
        tests.append([sum(row[j]*p**k*q**(d-k) for k,row in enumerate(rows))*
                      (-1)**(d-i) for j in range(len(rows[0]))])
    boundary = 1
    while not all(shifted_positive(r,boundary) for r in tests):
        boundary *= 2
        if boundary > 2048:
            return ("large boundary",cuts)
    for z in range(1,max(boundary,2)):
        s = sturm([val(r,z) for r in rows])
        if s != (d,d,0,0):
            return ("inspect",z,s)
    return ("all",boundary,cuts)

assert sturm([2,5,4,1]) == (2,2,0,0)
assert [sum(r) for r in gamma("overlap",0,3,0)] == [6,6]
assert [sum(r) for r in gamma("bipartite",1,1,1)] == [6,6]
print("packing bits per coefficient",W,flush=True)
failures = []
allcounts = Counter()
for n in (9,11,13,15,17,19):
    for kind in ("overlap","bipartite"):
        histogram = Counter()
        tailmax = (0,None)
        for c in range(n-1):
            for a in range(1,(n-c)//2+1):
                b = n-c-a
                rows = gamma(kind,a,b,c)
                res = certificate(rows)
                if res[0] != "all":
                    failures.append((kind,a,b,c,res))
                    print("EXCEPTION",failures[-1], "small integer screen",
                          [(z,sturm([val(r,z) for r in rows])) for z in (1,2,4,16,256,2**32)],
                          flush=True)
                else:
                    histogram[res[1]] += 1
                    if res[1]>tailmax[0]:
                        tailmax = (res[1],(a,b,c,res[2]))
                if time.monotonic()-start > 260:
                    break
            if time.monotonic()-start > 260:
                break
        allcounts[kind] += sum(histogram.values())
        print("rank/family",n,kind,"tail boundary histogram",dict(histogram),
              "largest boundary witness",tailmax,"seconds",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start > 260:
            break
    if time.monotonic()-start > 260:
        break
    a,b,c=(n-3)//2,(n-3)//2,3
    rows = gamma("bipartite",a,b,c)
    print("sample K_core join K_a,b", (c,a,b),"gamma at g=2", [val(r,2) for r in rows],
          "Sturm",sturm([val(r,2) for r in rows]),flush=True)
print("totals",dict(allcounts),"exceptions",len(failures),failures[:10],
      "elapsed",round(time.monotonic()-start,1))
```
