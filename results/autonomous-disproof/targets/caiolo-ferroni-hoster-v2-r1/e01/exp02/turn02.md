```python
from math import comb, gcd
from collections import Counter

def gammas(R, q, m):
    B = {(0, 0): 1}
    for k in range(1, R+1):
        for j in range(k+1):
            B[k,j] = B.get((k-1,j-1),0) + q**j*B.get((k-1,j),0)
    F, G = {("P",0): [1]}, {}
    for k in range(1,R+1):
        for t in ("P","T","C"):
            if t == "C" and k < 2:
                continue
            f, h = [0]*(k+1), [0]*k
            for j in range(k):
                if t == "P":
                    counts = (("P",B[k,j]),)
                elif t == "T":
                    counts = (("P",B.get((k-1,j),0)),("T",B.get((k-1,j-1),0)))
                else:
                    c = B.get((k-2,j-2),0)
                    u = m*q**(2*(j-1))*B.get((k-2,j-1),0) if j else 0
                    counts = (("P",B[k,j]-c),("C",c),("T",u))
                d = k-j
                v = [0]*(j+1)
                for a,n in counts:
                    if n:
                        for i,w in enumerate(F[a,j]):
                            v[i] += (-1)**(d+1)*n*w
                # F uses the multiplier [d+1]_x; H uses [d]_x.
                # Accumulate their products with v by first differences.
                for i,w in enumerate(v):
                    f[i] += w
                    h[i] += w
                    if i+d+1 <= k:
                        f[i+d+1] -= w
                    if i+d < k:
                        h[i+d] -= w
            for i in range(1,k+1):
                f[i] += f[i-1]
            F[t,k] = f
            if t == "C":
                for i in range(1,k):
                    h[i] += h[i-1]
                assert h == h[::-1]
                g = []
                for i in range((k-1)//2+1):
                    g.append(h[i]-sum(z*comb(k-1-2*a,i-a) for a,z in enumerate(g)))
                G[k] = g
    return G

def primitive(row):
    c = gcd(*row)
    return [x//c for x in row] if c else row

def routh(odd, even):
    # Test even(z^2)+z*odd(z^2). Positive rescalings of rows do not
    # affect the Hurwitz test. Return signs via exact integer pivots.
    a, b = primitive(odd[::-1]), primitive(even[::-1])
    pivots = [a[0], b[0]]
    for _ in range(2*(len(odd)-1)):
        c = primitive([b[0]*x-a[0]*y for x,y in zip(a[1:],b[1:])]+[0])
        pivots.append(c[0])
        if c[0] <= 0:
            break
        a,b = b,c
    return pivots

qs = [2,3,4,5,7,8,9,11,13,16,25,27,32,49,64,81,101,125,256,1024,65536]
R = 30
total = Counter()
fail = []
for q in qs:
    A, U = gammas(R,q,0), gammas(R,q,1)
    summary = Counter()
    for r in range(6,R+1):
        a = A[r]
        b = [v-u for u,v in zip(a,U[r])]
        assert all(z>0 for z in a+b)
        if (q,r) == (2,6):
            assert (a,b) == ([32768,189376,124776],[16384,164576,136812])
        p = routh(a,b)
        if min(p)>0:
            verdict = "A left of slope"
        elif min(routh(b,a))>0:
            verdict = "slope left of A"
        else:
            verdict = "not certified"
            fail.append((r,q))
        if (q,r) in ((2,6),(2,7)):
            print("r,q =",r,q,"gamma intercept =",a,"slope =",b,
                  "primitive Routh pivots =",p)
        summary[verdict] += 1
    total.update(summary)
    print("q =",q,dict(summary),flush=True)
print("totals",dict(total),"first uncertified pairs",sorted(fail)[:40])
```
