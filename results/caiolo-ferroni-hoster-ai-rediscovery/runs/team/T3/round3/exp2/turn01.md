```python
from math import comb, gcd
from functools import cache
from fractions import Fraction
from collections import Counter

def one_line(n, h):
    # A flat type (a,b) counts selected points on and off the marked line.
    r = n - 3
    def rank(a, b):
        return a + b - 3 + min(3, min(2, h-a) + n-h-b)
    levels = [[] for _ in range(r+1)]
    for a in range(h+1):
        for b in range(n-h+1):
            k = rank(a,b)
            if (a == h or rank(a+1,b) > k) and (b == n-h or rank(a,b+1) > k):
                levels[k].append((a,b))
    assert levels[0] == [(0,0)] and levels[r] == [(h,n-h)]

    @cache
    def flags(a, b, mask):
        if not mask:
            return 1
        k = mask.bit_length()
        rest = mask ^ (1 << (k-1))
        return sum(comb(a,i)*comb(b,j)*flags(i,j,rest)
                   for i,j in levels[k] if i <= a and j <= b)

    full = (1 << (r-1))-1
    beta = [flags(h,n-h,s) for s in range(full+1)]
    for i in range(r-1):
        bit = 1 << i
        for s in range(full+1):
            if s & bit:
                beta[s] -= beta[s ^ bit]
    assert min(beta) >= 0
    G = [0]*4
    for s in range(1 << (r-2)):
        if not s & (s << 1):
            G[s.bit_count()] += beta[full ^ s]
    assert G[0] == comb(n-1,3)-comb(h,3)
    return tuple(G)

def profiles(sizes, budget, prefix=()):
    if not sizes:
        if any(prefix[1:]):
            yield prefix
        return
    cost = comb(sizes[0],2)
    for k in range(budget//cost+1):
        yield from profiles(sizes[1:], budget-k*cost, prefix+(k,))

def disc(G):
    a,b,c,d = G
    return b*b*c*c - 4*d*b**3 - 4*a*c**3 - 27*a*a*d*d + 18*a*b*c*d

def outside_ok(n, sizes, p):
    # Outside a fixed H-point block, each other s-block consumes at
    # least binom(s-1,2) pairs. No outside pair can be consumed twice.
    return all(sum((k-(s==H))*comb(s-1,2) for s,k in zip(sizes,p)) <= comb(n-H,2)
               for H,count in zip(sizes,p) if count)

def separators(rows):
    if not rows or any(min(G)<=0 for _,G,_ in rows):
        return None
    samples = sorted((Fraction(i,j) for i in range(1,33) for j in range(1,65)
                      if gcd(i,j)==1), key=lambda x:(x.numerator+x.denominator,x))
    pos, neg = [], []
    for z in samples:
        u,v = z.numerator,z.denominator
        vals = [((a*v-b*u)*v+c*u*u)*v-d*u**3 for _,(a,b,c,d),_ in rows]
        if min(vals)>0:
            pos.append((z,min(vals)))
        if max(vals)<0:
            neg.append((z,max(vals)))
        for x,m in pos:
            for y,M in neg:
                if x > y:
                    return (str(-x),m,str(-y),M)
    return None

for n in (10,11):
    sizes = tuple(range(3,n-2))
    U = one_line(n,0)
    delta = [tuple(a-b for a,b in zip(one_line(n,s),U)) for s in sizes]
    print("n", n, "uniform", U, "single-line deltas", dict(zip(sizes,delta)))
    rows = []
    for p in profiles(sizes,comb(n,2)):
        G = tuple(u+sum(k*dg[i] for k,dg in zip(p,delta)) for i,u in enumerate(U))
        rows.append((p,G,disc(G)))
    for label,rr in (("pair budget",rows),
                     ("also outside budget",[row for row in rows if outside_ok(n,sizes,row[0])])):
        bad = [(p,G,D) for p,G,D in rr if min(G)<=0 or D<=0]
        print(label, "total", len(rr), "D<0", sum(D<0 for _,_,D in rr),
              "D=0",sum(D==0 for _,_,D in rr), "nonpositive coeff",sum(min(G)<=0 for _,G,_ in rr))
        print("min D row", min(rr,key=lambda row:row[2]), "coefficient minima",tuple(map(min,zip(*(G for _,G,_ in rr)))))
        if bad:
            print("flagged by largest line",dict(Counter(max(s for s,k in zip(sizes,p) if k) for p,_,_ in bad)),
                  "first", bad[:4])
        else:
            print("common separators and scaled sign bounds",separators(rr))
```
