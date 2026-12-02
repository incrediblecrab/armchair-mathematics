```python
from math import comb, gcd, lcm
from itertools import accumulate
from functools import reduce

def pencils(R, q):
    G = [[1]]
    for k in range(1, R+1):
        G.append([1] + [G[k-1][j-1] + q**j*G[k-1][j] for j in range(1,k)] + [1])
    def g(k,j):
        return G[k][j] if 0 <= j <= k else 0
    F = {("P",0): [1]}
    out = {}
    for k in range(1,R+1):
        for t in (("P","B","E") if k >= 2 else ("P","B")):
            diff, top = [0]*(k+2), [0]*(k+1)
            for j in range(k):
                if t == "P":
                    counts = [("P",g(k,j))]
                elif t == "B":
                    counts = [("P",g(k-1,j)),("B",g(k-1,j-1))]
                else:
                    e = g(k-2,j-2)
                    counts = [("P",g(k,j)-e),("E",e),
                              ("B",q**(2*j-2)*g(k-2,j-1) if j else 0)]
                d = k-j
                for u,c in counts:
                    if not c:
                        continue
                    c *= (-1)**(d+1)
                    for i,a in enumerate(F[u,j]):
                        v = c*a
                        diff[i] += v
                        diff[i+d+1] -= v
                        top[i+d] += v
            # Prop. 4.6: convolve with [1,...,1] via prefix sums.
            f = list(accumulate(diff))[:-1]
            F[t,k] = f
            if t == "B":
                continue
            # Prop. 4.7: cancel the highest term of each convolution kernel.
            h = [a-b for a,b in zip(f,top)]
            assert h[-1] == 0 and h[:-1] == h[-2::-1]
            a = h[:(k-1)//2+1]
            for i in range(len(a)):
                for l in range(i+1,len(a)):
                    a[l] -= a[i]*comb(k-1-2*i,l-i)
            if t == "P":
                p = a
            else:
                out[k] = p, [u-v for u,v in zip(a,p)]
    return out

def order(p,s,q):
    # Isolate roots of both polynomials in the same subdivision tree.
    # After y=-q*u/(1-u), the entries are Bernstein coefficients on [0,1].
    m = len(p)-1
    L = lcm(*(comb(m,i) for i in range(m+1)))
    def bern(a):
        v = [c*(-q)**i*(L//comb(m,i)) for i,c in enumerate(a)]
        g = reduce(gcd,v)
        return [c//g for c in v]
    def var(a):
        signs = [x>0 for x in a if x]
        return sum(i!=j for i,j in zip(signs,signs[1:]))
    def split(a):
        left,right = [],[]
        for k in range(m,-1,-1):
            left.append(a[0]<<k)
            right.append(a[-1]<<k)
            a = [u+v for u,v in zip(a,a[1:])]
        return left,right[::-1]
    def walk(a,b,depth=0):
        i,j = var(a),var(b)
        if i+j <= 1:
            return "P"*i+"S"*j
        if depth == 160:
            return "?"
        al,ar = split(a)
        bl,br = split(b)
        mid = ("P" if al[-1]==0 else "")+("S" if bl[-1]==0 else "")
        return walk(al,bl,depth+1)+("=" if mid=="PS" else mid)+walk(ar,br,depth+1)
    return walk(bern(p),bern(s))

groups = [(64,[2,3,4,5,7,8,9,16]), (48,[11,13,17,25,27,32,49,64,127]),
          (36,[256,1024,65536])]
bad = []
tested = 0
for R,qs in groups:
    for q in qs:
        V = pencils(R,q)
        if q == 2:
            assert V[7] == ([2097152,16694272,20788128,2329560],
                            [1048576,15346176,24836144,3220560])
        for r in range(5,R+1):
            p,s = V[r]
            assert min(p+s)>0 and p[0]==q**comb(r,2) and s[0]*q==p[0]
            o = order(p,s,q)
            if o != "SP"*(len(p)-1):
                bad.append((q,r,o))
            tested += 1
        print("q",q,"ranks 5..",R,"cumulative tested",tested,
              "exceptions",len(bad),"first",bad[:2],flush=True)
print("All exceptions:",bad)
```
