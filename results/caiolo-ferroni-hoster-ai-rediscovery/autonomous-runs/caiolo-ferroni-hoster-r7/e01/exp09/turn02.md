```python
from functools import cache
from fractions import Fraction
from math import comb

@cache
def S(n, k):
    if k < 0 or k > n:
        return 0
    if n == k:
        return 1
    if k == 0:
        return 0
    return S(n-1, k-1) + k*S(n-1, k)

@cache
def jump(b, j, m):
    s = b-j
    full = sum(comb(b,z)*S(b-z,s)*m**(j-z) for z in range(j+1))
    missing = S(b-1,s)*m**(j-1)       # distinguished singleton zero part
    surviving = S(b-1,s-1)*m**j       # no zero part, distinguished singleton free
    return full, missing, surviving

@cache
def pair(b, d, m):
    # Full-mark gamma and the change on deleting one coordinate.
    # A full-geometry flag cannot contain singleton zero sets {i} and {j}
    # for i != j. Thus the loss on deleting b-k coordinates is (b-k)*loss.
    D = (d-1)//2
    g = [(-1)**(d+1+i)*comb(d-1-i,i) for i in range(D+1)]
    loss = [0]*(D+1)
    for j in range(1,d):
        T, A, B = jump(b,j,m)
        y, z = pair(b-j,d-j,m)
        for i in range(len(y)):
            u, v = T*y[i], A*y[i]+B*z[i]
            for l in range(j//2+1):
                c = (-1)**(j+1+l)*comb(j-l,l)
                g[i+l] += c*u
                loss[i+l] += c*v
    return tuple(g), tuple(loss)

def G(n,k,r,m):
    g,z = pair(n,r,m)
    return tuple(a-(n-k)*b for a,b in zip(g,z))

assert G(6,1,6,3) == (40040,455696,439178)
assert G(6,6,6,3) == (58240,684916,670888)
assert G(8,7,7,2) == (1942143,51491797,132176324,24768135)
assert G(24,23,7,2) == (19914946572763,891679744529521,3148669869055212,755711891398211)

def delta(row):
    out = []
    while row:
        out.append(row[0])
        row = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(row,row[1:])]
    return out

def table(r, full, trunc):
    # Newton coefficients about n=r,m=2. At proper rank j a flat has
    # at most 2j coordinates in its zero or nonsingleton blocks, and all
    # earlier flats in the flag are supported on these same coordinates.
    # At either symmetric marking endpoint the flag count has n-degree
    # <=2(r-1), and the cumulative free-phase exponent is <=r-1.
    rows = [delta([G(n,n if full else 0,r,m) for m in range(2,r+2)])
            for n in range(r,r+(2*r-1 if trunc else 1))]
    return [p for col in zip(*rows) for p in delta(list(col))]

def common_sign(w, polys, corners):
    def val(p):
        return sum(a*b for a,b in zip(w,p))
    v0 = val(corners[0])
    if not v0:
        return 0
    s = 1 if v0 > 0 else -1
    return s if all(s*val(c)>0 for c in corners[1:]) and all(s*val(p)>=0 for p in polys) else 0

def certify(r, trunc):
    d = (r-1)//2
    tables = [table(r,full,trunc) for full in (False,True)]
    corners = [T[0] for T in tables]
    # Check high-degree and corner Newton coefficients first.
    polys = list(dict.fromkeys(p for T in tables for p in (T[-1],T[0],*T) if any(p)))
    assert common_sign([1]+[0]*d,polys,corners) == 1
    lead = common_sign([0]*d+[(-1)**d],polys,corners)
    grid = sorted({Fraction(a,16)*2**max(e,0)/2**max(-e,0)
                   for e in range(-2*r-2,10) for a in range(16,32)})
    witnesses = [(Fraction(0),1)]
    for h in grid:
        a,b = -h.numerator,h.denominator
        w = [a**i*b**(d-i) for i in range(d+1)]
        sign = common_sign(w,polys,corners)
        if not sign:
            continue
        if sign != witnesses[-1][1]:
            witnesses.append((h,sign))
        elif len(witnesses)>1:
            prev = witnesses[-1][0]
            if (h.numerator+h.denominator,h.denominator) < (prev.numerator+prev.denominator,prev.denominator):
                witnesses[-1] = (h,sign)
    if lead and lead != witnesses[-1][1]:
        witnesses.append((None,lead))
    elif lead and witnesses[-1][0] != 0:
        witnesses[-1] = (None,lead)
    nodes = ["-inf" if h is None else str(-h) for h,_ in witnesses]
    print(("all truncations" if trunc else "full rank"),r,
          "distinct negative roots certified >=",len(nodes)-1,"of",d,
          "nodes",nodes,flush=True)
    if r==7 and trunc:
        for a,b in [(-1,8),(-1,1)]:
            w = [a**i*b**(d-i) for i in range(d+1)]
            for label,T in zip(("k=0","k=n"),tables):
                vals = [sum(x*y for x,y in zip(w,p)) for p in T]
                print("rank7",label,"node",Fraction(a,b),"corner",vals[0],
                      "range",min(vals),max(vals),"zero",vals.count(0),flush=True)

for r in range(6,17):
    certify(r,True)
    certify(r,False)
```
