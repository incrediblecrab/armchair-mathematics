```python
from functools import cache
from fractions import Fraction
from math import comb

@cache
def geom(j):
    # Gamma coefficients of 1+x+...+x^j.
    return [(-1)**k * comb(j-k,k) for k in range(j//2+1)]

def gauss(n,t):
    g = [[1]]
    powers = [t**i for i in range(n)]
    for a in range(1,n+1):
        p = g[-1]
        g.append([1]+[p[i-1]+powers[i]*p[i] for i in range(1,a)]+[1])
    return g

def gamma(n,r,q,s,bound=False):
    # Props. 4.6-4.7: (F*)^{-1} H* = (zeta^rev)^sgn.
    # a,b are residual dimensions; there is just one transition to the top.
    G,J = gauss(n,q),gauss(n,s)
    H = {}
    for a in range(n+1):
        for b in range(n+1):
            d = a+b-(2*n-r)
            if d <= 0:
                continue
            v = [abs(c) if bound else (-1)**(d+1)*c for c in geom(d-1)]
            for l in range(1,d):
                tail = [0]*((d-l-1)//2+1)
                for i in range(max(0,l-b),min(a,l)+1):
                    j = l-i
                    w = G[a][i]*J[b][j]
                    for k,c in enumerate(H[a-i,b-j]):
                        tail[k] += w*c
                for m,c in enumerate(geom(l)):
                    w = abs(c) if bound else (-1)**(l+1)*c
                    for k,y in enumerate(tail):
                        v[k+m] += w*y
            H[a,b] = v
    return H[n,n]

def unpack(v,width,slots):
    B = 1 << (8*width)
    data = abs(v).to_bytes(width*slots,"little")
    sg = -1 if v<0 else 1
    carry = 0
    out = []
    for pos in range(0,len(data),width):
        u = int.from_bytes(data[pos:pos+width],"little")+carry
        carry = int(2*u>B)
        out.append(sg*(u-B*carry))
    assert carry == 0
    return out

def shifted_gamma(n,r):
    # Q=q-2, S=s-2. Along each flag, degrees of Gaussian factors in q
    # sum to at most binom(n,2), and likewise in s.
    D = comb(n,2)
    stride = D+1
    # With all signs removed, evaluation at Q=S=1 bounds the coefficient
    # l1 norm of each output; balanced Kronecker decoding is therefore exact.
    bounds = gamma(n,r,3,3,True)
    width = ((2*max(bounds)+1).bit_length()+7)//8
    B = 1 << (8*width)
    packed = gamma(n,r,2+B,2+(1 << (8*width*stride)))
    rows = [unpack(v,width,stride**2) for v in packed]
    assert all(sum(map(abs,row)) <= b for row,b in zip(rows,bounds))
    for q,s in [(2,2),(4,7)]:
        actual = [sum(v*(q-2)**(e%stride)*(s-2)**(e//stride)
                      for e,v in enumerate(row)) for row in rows]
        assert actual == gamma(n,r,q,s)
    vec = list(zip(*rows))
    assert all(vec[i+stride*j] == vec[j+stride*i]
               for i in range(stride) for j in range(i))
    return [vec[0]]+[vec[i+stride*j] for i in range(stride) for j in range(i+1)
                      if i+j and any(vec[i+stride*j])]

def evalneg(g,p,bs):
    v = g[0]
    for i in range(1,len(g)):
        v = -p*v+bs[i]*g[i]
    return v

def probes(gs):
    k = len(gs[0])-1
    assert gs[0][0]>0 and gs[0][-1]>0
    assert all(g[0]>=0 and g[-1]>=0 for g in gs)
    mesh = sorted({Fraction(i,64)*Fraction(2)**e for e in range(-18,20)
                   for i in range(64,128)})
    blocks = []
    for u in mesh:
        p,b = u.numerator,u.denominator
        bs = [b**i for i in range(k+1)]
        v = evalneg(gs[0],p,bs)
        if not v:
            continue
        sign = 1 if v>0 else -1
        if all(sign*evalneg(g,p,bs)>=0 for g in reversed(gs[1:])):
            if not blocks or sign != blocks[-1][0]:
                blocks.append((sign,[]))
            blocks[-1][1].append(u)
    best = [(sig,str(min(us,key=lambda u:(u.denominator,u.numerator)))) for sig,us in blocks]
    path = [(1,"0")]+best+[((-1)**k,"infinity")]
    changes = sum(a[0]!=b[0] for a,b in zip(path,path[1:]))
    return changes,best

assert gamma(4,6,2,2) == [12096,188728,226169]
assert gamma(4,7,2,2) == [11264,325648,901448,181606]
assert gamma(5,8,2,2) == [3461120,141653008,647302572,384230273]
for n in range(6,11):
    r = 2*n-2
    gs = shifted_gamma(n,r)
    changes,cert = probes(gs)
    print("n,r", (n,r), "distinct-index nonzero shifted monomials up to symmetry",len(gs),
          "gamma degree",len(gs[0])-1,"certified negative roots for ALL real q,s>=2",
          changes,"(sign, -t) probes",cert,flush=True)
```
