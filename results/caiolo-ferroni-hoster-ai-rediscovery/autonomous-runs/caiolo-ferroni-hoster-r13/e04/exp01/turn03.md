```python
from math import comb, cos, pi, gcd, floor
from functools import reduce
from fractions import Fraction
from collections import Counter

# Test whether the narrowing gaps at large q can be excluded for ALL field
# sizes, not just the sampled ones. All arithmetic certifying signs is integral.
anchor = 64

def prime_power(q):
    p = next((p for p in range(2, q+1) if q % p == 0))
    while q % p == 0:
        q //= p
    return q == 1

def separators(r):
    # The leading rescaled gamma polynomial is the path matching polynomial
    # sum_i binom(r-1-i,i)(-t)^i. Its roots only suggest rational separators.
    ts = [0.25/cos(pi*i/r)**2 for i in range(1, (r-1)//2+1)]
    ans = []
    for a,b in zip(ts,ts[1:]):
        lo,hi = (3*a+2*b)/5,(2*a+3*b)/5
        den = 1
        while floor(lo*den)+1 >= hi*den:
            den *= 2
        ans.append(Fraction(floor(lo*den)+1,den))
    return ans

def all_gammas(n,q):
    # Exact Kronecker encoding of the x-polynomials. A chain embeds in an
    # ambient complete flag; there are < 2^n q^binom(n,2) such flags, at
    # most 2^n choices of ranks, and each chain's box product has l1 norm
    # at most 2^n. H* is nonnegative, so its base-X digits are unambiguous.
    shift = comb(n,2)*q.bit_length()+4*n+8
    X = 1 << shift
    box = [1]
    for _ in range(n):
        box.append(X*box[-1]+1)
    Q = [[1]]
    for j in range(1,n+1):
        Q.append([1]+[Q[-1][i-1]+q**i*Q[-1][i] for i in range(1,j)]+[1])
    coeff = {}
    for j in range(1,n+1):
        for k in range(1,min(n-1,j)+1):
            coeff[j,k] = [
                ((-1)**(k-d+1)*box[k-d],
                 q**(j-k)*Q[j-1-d][k-1-d], Q[j-d][k-d])
                for d in range(k)]
    C = {0:[1]+[0]*(n-1)}
    ans = {}
    for mask in range(1,1<<n):
        j = mask.bit_length()
        old = C[mask ^ (1<<(j-1))]
        new = [0]*n
        for k in range(1,min(n-1,j)+1):
            new[k] = sum(s*(u*old[d]+v*new[d])
                         for d,(s,u,v) in enumerate(coeff[j,k]))
        total = [a+b for a,b in zip(old,new)]
        if j != n:
            C[mask] = total
            continue
        for r in range(5,n+1):
            y = sum((-1)**(r-d+1)*box[r-d-1]*total[d] for d in range(r))
            h = []
            for _ in range(r):
                h.append(y & (X-1))
                y >>= shift
            assert y == 0 and h == h[::-1]
            g = []
            for i in range((r-1)//2+1):
                g.append(h[i]-sum(c*comb(r-1-2*k,i-k) for k,c in enumerate(g)))
            ans[mask,r] = tuple(g)
    return ans

def primitive(a):
    while a and a[-1]==0:
        a.pop()
    if a:
        c = reduce(gcd,a,0)
        if c != 1:
            a = [v//c for v in a]
    return a

def variations(x):
    s = [a>0 for a in x if a]
    return sum(a!=b for a,b in zip(s,s[1:]))

def sturm(g):
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a]
    while b:
        seq.append(b)
        while len(a)>=len(b):
            k = len(a)-len(b)
            c,t = abs(b[-1]),a[-1]*(1 if b[-1]>0 else -1)
            a = primitive([c*v-(t*b[i-k] if i>=k else 0)
                           for i,v in enumerate(a)])
        a,b = b,[-v for v in a]
    return (variations([s[-1]*(-1)**(len(s)-1) for s in seq]),
            variations([s[0] for s in seq]),len(seq[-1])-1)

seps = {r:separators(r) for r in range(5,11)}
print("rational t for G(-q*t):", {r:list(map(str,v)) for r,v in seps.items()},flush=True)
finite = Counter()
weights = Counter()
misses = []
families = 0

for n in range(5,11):
    for q in filter(prime_power,range(2,anchor)):
        for (mask,r),g in all_gammas(n,q).items():
            v,w,e = sturm(g)
            finite[r,v,w,e] += 1
            if (v,w,e)!=((r-1)//2,0,0) or min(g)<=0:
                misses.append(("finite",n,q,mask,r,g,(v,w,e)))

    samples = [all_gammas(n,anchor+j) for j in range(comb(n,2)+2)]
    for (mask,r) in samples[0]:
        families += 1
        m = (r-1)//2
        D = (r-1)*(n-r+1)+comb(r-1,2)
        # A partial flag with successive block widths b_i has q-degree
        # sum_{i<j} b_i*b_j, by echelon cells. Keeping selected cells
        # cannot increase it. Omitting i isolated proper ranks other than
        # r-1 costs i degrees, so deg_q(g_i) <= D-i, also after taking beta.
        ev = []
        for j in range(D+2):
            q = anchor+j
            ev.append(tuple(a*q**i for i,a in enumerate(samples[j][mask,r])))
        probes = [[1]+[0]*m]
        for j,t in enumerate(seps[r],1):
            probes.append([(-1)**(i+j)*t.numerator**i*t.denominator**(m-i)
                           for i in range(m+1)])
        probes.append([0]*m+[1])
        for p,probe in enumerate(probes):
            a = [sum(u*v for u,v in zip(row,probe)) for row in ev]
            for i in range(D+1):
                v = a[0]
                weights[r,(v>0)-(v<0)] += 1
                if v<0 or (i==0 and v==0):
                    misses.append(("Newton",n,mask,r,p,i,v))
                a = [y-x for x,y in zip(a,a[1:])]
            assert a==[0], (n,mask,r,p,D,a)
    print("finished",n,"cumulative families",families,"finite tests",sum(finite.values()),
          "Newton weights",sum(weights.values()),"exceptions",len(misses),flush=True)

print("finite Sturm counts (rank,Vneg,Vzero,gcd degree):",sorted(finite.items()))
print("Newton weights (rank,sign):",sorted(weights.items()))
print("exceptions",len(misses),misses[:12])
```
