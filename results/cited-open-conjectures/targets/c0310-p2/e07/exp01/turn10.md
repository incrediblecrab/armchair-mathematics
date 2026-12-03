```python
from fractions import Fraction as F
from math import comb, factorial, gcd, lcm

K = 384

def direct(n):
    v = [1, 0, 0, 0, 0]
    for h in range(1, n+1):
        a = n+1-h
        v = [a*v[k] + (2*h*v[k-1] if k else 0) for k in range(5)]
    return v  # t = 2y

def unit_moments():
    w = [[int(d == k == 0) for k in range(5)] for d in range(5)]
    out = []
    for n in range(1, K+2):
        out.append(tuple(sum(row[k] for row in w) for k in range(5)))
        if n == K+1:
            break
        v = [[(n+d)*row[k] - (2*d*row[k-1] if k else 0)
              for k in range(5)] for d,row in enumerate(w)]
        w = [row.copy() for row in v]
        for d in range(1, 5):
            for k in range(d, 5):
                w[d][k] += 2*v[d-1][k-1]
                if k >= 3:
                    w[d][k] -= 8*v[d-1][k-3]
                if k >= 4:
                    w[d][k] -= 8*v[d-1][k-4]
    return out

def stieltjes(mom):
    S = lcm(*range(1, K+6))
    for n,row in enumerate(mom):
        fact = factorial(n)
        for k,b in enumerate(row):
            if (b*S**k) % fact:
                S = lcm(S, fact//gcd(fact,b))
    old = None
    col = [tuple(b*S**k for k,b in enumerate(row)) for row in mom]
    norm = (0,0,0,0,0)
    out = []
    for j in range(1, K+1):
        base = (j+1)//2
        a,b,c,d,e = norm
        nxt = []
        for n in range(1, len(col)):
            f,g,h,i,k = col[n]
            if old is not None:
                v,w,x,y,z = old[n]
                f -= a*v
                g -= b*v+a*w
                h -= c*v+b*w+a*x
                i -= d*v+c*w+b*x+a*y
                k -= e*v+d*w+c*x+b*y+a*z
            entry = (f,g,h,i,k)
            assert all(v % base == 0 for v in entry)
            nxt.append(tuple(v//base for v in entry))
        old,col = col,nxt
        assert old[0][0] == col[0][0] == 1
        q = [1]
        for k in range(1,5):
            q.append(col[0][k] - sum(old[0][i]*q[k-i] for i in range(1,k+1)))
        norm = tuple(q)
        out.append(tuple(F(q[k], (2*S)**k) for k in range(5)))
    return out

def logjet(v):
    u = [F(0)]
    for k in range(1,5):
        u.append(v[k] - sum((i*u[i]*v[k-i] for i in range(1,k)), F(0))/k)
    assert all(isinstance(x,F) for x in u)
    return u

def floor1000(x):
    assert isinstance(x,F)
    return (1000*x.numerator)//x.denominator

def certificate(alpha,name):
    logs = [logjet(v) for v in alpha]
    H = [F(0)]
    for n in range(1,K+1):
        H.append(H[-1]+F(1,n))
    # Leading and once-shifted contiguous determinants give this same
    # first log derivative independently of the Stieltjes extraction.
    assert all(v[1] == 1+H[h//2] for h,v in enumerate(logs,1))

    for lowerD in (8,56):
        sums = [F(0)]*5
        slopes = [None]*5
        mina = None
        failures = []
        worst = None
        for h,row in enumerate(logs,1):
            for k in range(1,5):
                sums[k] += row[k]
            mina = min(mina,row[1]) if mina is not None else row[1]
            for k in (2,3,4):
                ratio = row[k]/row[1]
                slopes[k] = min(slopes[k],ratio) if slopes[k] is not None else ratio
            b = [0,0]+[sums[k]-slopes[k]*sums[1] for k in (2,3,4)]
            A0 = sums[1] + max(0,lowerD-h)*mina
            poly = [24*b[4],24*(b[3]+slopes[4]),12*b[2]+24*slopes[3],
                    12*slopes[2],F(1)]
            shifted = [sum((comb(i,j)*poly[i]*A0**(i-j) for i in range(j,5)), F(0))
                       for j in range(5)]
            if shifted[0] <= 0 or min(shifted) < 0:
                failures.append(h)
            margin = shifted[0]/A0**4
            if worst is None or margin < worst[0]:
                worst = (margin,h)
        print(name,"D >=",lowerD,"max height <=",K,"uncertified heights",failures,
              "least margin ratio (floor in thousandths, height)",
              (floor1000(worst[0]),worst[1]),flush=True)
    for h in (1,2,3,4,8,16,32,64,128,256,K):
        row = logs[h-1]
        if h <= 4:
            print(name,"h",h,"normalized alpha",tuple(map(str,alpha[h-1])),flush=True)
        else:
            print(name,"h",h,"floor(1000*logjet[k]/h^(k-1))",
                  [floor1000(row[k]/h**(k-1)) for k in range(1,5)],flush=True)
    for k in (2,3,4):
        for parity in (0,1):
            vals = [(row[k]/h**(k-1),h) for h,row in enumerate(logs,1) if h%2==parity]
            lo,hi = min(vals),max(vals)
            print(name,"order,parity",k,parity,"extreme scaled logjets (floors,heights)",
                  (floor1000(lo[0]),lo[1]),(floor1000(hi[0]),hi[1]),flush=True)

# Run the defining-product case first. A failed path bound is never
# classified as a negative coefficient of a minor.
for name,rows in (("defining product",[direct(n) for n in range(K+1)]),
                  ("unit-only",unit_moments())):
    certificate(stieltjes(rows),name)
```
