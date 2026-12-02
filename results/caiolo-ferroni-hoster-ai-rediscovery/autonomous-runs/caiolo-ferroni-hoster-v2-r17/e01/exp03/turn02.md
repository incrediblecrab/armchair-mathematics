```python
from math import comb, gcd, lcm
from functools import reduce

def pencils(R, q):
    G = [[1]]
    for k in range(1, R+1):
        G.append([1]+[G[k-1][j-1]+q**j*G[k-1][j] for j in range(1,k)]+[1])
    def g(k,j):
        return G[k][j] if 0 <= j <= k else 0
    # Gamma coefficients of 1+x+...+x^d, with symmetry degree d.
    I = [[(-1)**i*comb(d-i,i) for i in range(d//2+1)] for d in range(R+1)]
    def addprod(dst, p, f, c):
        for i,a in enumerate(p):
            for j,b in enumerate(f):
                dst[i+j] += c*a*b
    F = {("P",0):[1]}
    out = {}
    for k in range(1,R+1):
        for typ in (("P","B","E") if k>=2 else ("P","B")):
            # E denotes the one-point enlargement. P is the undeformed lattice.
            f, h = [0]*(1+k//2), [0]*(1+(k-1)//2)
            for j in range(k):
                if typ == "P":
                    counts = [("P",g(k,j))]
                elif typ == "B":
                    counts = [("P",g(k-1,j)),("B",g(k-1,j-1))]
                else:
                    e = g(k-2,j-2)
                    counts = [("P",g(k,j)-e),("E",e),
                              ("B",q**(2*j-2)*g(k-2,j-1) if j else 0)]
                d = k-j
                for t,c in counts:
                    if c:
                        v = F[t,j]
                        sign = (-1)**(d+1)
                        # Props. 4.6-4.7: in H the highest monomial of [d+1]_x cancels.
                        addprod(f,v,I[d],sign*c)
                        addprod(h,v,I[d-1],sign*c)
            F[typ,k] = f
            if typ == "P":
                p = h
            elif typ == "E":
                out[k] = (p,[a-b for a,b in zip(h,p)])
    return out

def variations(a):
    s = [x>0 for x in a if x]
    return sum(i!=j for i,j in zip(s,s[1:]))

def bisect_bernstein(a):
    m = len(a)-1
    left, right = [], []
    for k in range(m,-1,-1):
        left.append(a[0]<<k)
        right.append(a[-1]<<k)
        a = [u+v for u,v in zip(a,a[1:])]
    return left,right[::-1]

def root_order(p,s,q):
    # Descartes subdivision on 0<u<1, with gamma variable -q*u/(1-u).
    m = len(p)-1
    scale = lcm(*(comb(m,j) for j in range(m+1)))
    def bern(a):
        v = [c*(-q)**j*(scale//comb(m,j)) for j,c in enumerate(a)]
        d = reduce(gcd,v)
        return [c//d for c in v]
    def walk(a,b,depth=0):
        i,j = variations(a), variations(b)
        if i+j<=1:
            return "P"*i+"S"*j
        if depth==192:
            return "?"
        al,ar = bisect_bernstein(a)
        bl,br = bisect_bernstein(b)
        mid = ("P" if al[-1]==0 else "")+("S" if bl[-1]==0 else "")
        if mid=="PS":
            mid="="
        return walk(al,bl,depth+1)+mid+walk(ar,br,depth+1)
    return walk(bern(p),bern(s))

qs = [2,3,4,5,7,8,9,11,16,25,32,49,64,127,256,1024,65536]
fail = []
for q0 in qs:
    V = pencils(32,q0)
    if q0==2:
        assert V[5]==([1024,3872,900],[512,3136,888])
        assert V[6]==([32768,189376,124776],[16384,164576,136812])
        print("rank 7 q=2 pencil:", V[7])
    for r in range(5,33):
        p,s = V[r]
        assert p[0]==q0**comb(r,2) and s[0]*q0==p[0]
        order = root_order(p,s,q0)
        if order!="SP"*(len(p)-1):
            fail.append((r,q0,order))
    print("q =",q0,"exceptions so far:",len(fail),flush=True)
print("strict alternations:",28*len(qs)-len(fail),"of",28*len(qs))
print("first exceptions:",fail[:30])
```
