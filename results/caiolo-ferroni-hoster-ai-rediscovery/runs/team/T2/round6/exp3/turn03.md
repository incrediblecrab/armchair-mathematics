```python
from fractions import Fraction
from itertools import accumulate
from math import comb, factorial, prod

R = 96
S = [[0]*(R+1) for _ in range(R+1)]
S[0][0] = 1
C = [[comb(n,j) for j in range(n+1)] for n in range(R+1)]
for n in range(1,R+1):
    for j in range(1,n+1):
        S[n][j] = S[n-1][j-1] + j*S[n-1][j]

def gamma(h):
    n = len(h)-1
    assert h == h[::-1]
    h = h[:]
    g = []
    for i in range(n//2+1):
        a = h[i]
        g.append(a)
        for j,c in enumerate(C[n-2*i]):
            h[i+j] -= a*c
    assert not any(h)
    return tuple(g)

def evaluate(m):
    W = [1]
    B, E = [None], [None]
    pw = [m**i for i in range(R+1)]
    pairs = {}
    for r in range(1,R+1):
        W = [1] + [(1+j*m)*W[j]+W[j-1] for j in range(1,r)] + [1]
        s = (-1)**(r+1)
        b, e = [s]+[0]*(r-1)+[-s], [0]*(r+1)
        for p in range(1,r):
            h = r-p
            a = (-1)**(h+1)
            w = a*W[p]
            v = a*S[r-1][p]*pw[h-1]
            u = a*S[r-1][p-1]*pw[h]
            for i,(bp,ep) in enumerate(zip(B[p],E[p])):
                cb, ce = w*bp, v*bp+u*ep
                b[i] += cb
                b[i+h+1] -= cb
                e[i] += ce
                e[i+h+1] -= ce
        assert sum(b) == sum(e) == 0
        B.append(list(accumulate(b[:-1])))
        E.append(list(accumulate(e[:-1])))
        if r >= 2 and (m <= r+2 or m == 128):
            empty = gamma([a-r*c for a,c in zip(B[r],E[r])])
            full = gamma(B[r])
            common = prod(1+i*m for i in range(r-1))
            assert (empty[0],full[0]) == (common*(r-1)*(m-1),common*(1+(r-1)*m))
            pairs[r] = (empty,full)
    return pairs

V = {m:evaluate(m) for m in [*range(2,R+3),128]}
assert V[2][7][0] == (62370,1505700,3719100,685440)

def bases(r,k):
    data = [V[m][r][k] for m in range(2,r+2)]
    newt, divided = [], []
    while data:
        row = data[0]
        den = factorial(len(newt))
        assert all(x % den == 0 for x in row)
        newt.append(row)
        divided.append(tuple(x//den for x in row))
        data = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(data,data[1:])]
    # Convert the falling-factorial expansion to ordinary powers of u=m-2.
    mon = [divided[-1]]
    for j in range(r-2,-1,-1):
        mon = [tuple(a-j*b for a,b in zip(divided[j],mon[0]))] + [
            tuple(a-j*b for a,b in zip(v,w)) for v,w in zip(mon,mon[1:])] + [mon[-1]]
    for m in (r+2,128):
        assert tuple(sum(x*(m-2)**i for i,x in enumerate(col))
                     for col in zip(*mon)) == V[m][r][k]
    return mon, newt

def signed_value(row,a,bits):
    # Positive scaling of row(-a / 2**bits).
    y = row[-1]
    shift = 0
    for i in range(len(row)-2,-1,-1):
        shift += bits
        y = (row[i]<<shift) - a*y
    return y

def certificate(rows,r):
    d = len(rows[0])-1
    if not all(v[0]>0 and v[-1]>0 for v in rows):
        return None
    if d < 2:
        return []
    for bits in (4,6,8):
        runs = []
        for ex in range(-r-3,2*r.bit_length()+4):
            h = max(0,bits-ex)
            for i in range(2**bits,2**(bits+1)):
                a = i<<max(0,ex-bits)
                y = signed_value(rows[0],a,h)
                if not y:
                    continue
                sign = 1 if y>0 else -1
                if not runs or runs[-1][0] != sign:
                    runs.append((sign,[]))
                runs[-1][1].append((a,h))
        if len(runs) != d+1 or runs[0][0] != 1:
            continue
        cuts = []
        for s,pts in runs[1:-1]:
            for i in sorted(range(len(pts)),key=lambda i:abs(2*i+1-len(pts))):
                a,h = pts[i]
                if all(s*signed_value(v,a,h)>0 for v in rows[1:]):
                    cuts.append(-Fraction(a,1<<h))
                    break
            else:
                break
        if len(cuts) == d-1:
            return cuts
    return None

result = {"power":[], "Newton only":[], "unresolved":[]}
for r in range(2,R+1):
    a, n = bases(r,0)
    b, o = bases(r,1)
    cuts = certificate(a+b,r)
    mode = "power"
    if cuts is None:
        cuts = certificate(n+o,r)
        mode = "Newton only" if cuts is not None else "unresolved"
    result[mode].append(r)
    if r in (16,32,48,64,80,96) or mode != "power":
        print(r,mode,"number of cuts",None if cuts is None else len(cuts),
              "nearest/farthest",None if not cuts else (str(cuts[0]),str(cuts[-1])),
              flush=True)
print("Coverage by basis:",result)
```
