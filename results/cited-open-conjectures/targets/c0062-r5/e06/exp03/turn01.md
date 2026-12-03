```python
from collections import Counter
from functools import cache
from itertools import product, accumulate
from math import comb, factorial

def clean(c):
    return {x:v for x,v in c.items() if v}

def key(c):
    return tuple(sorted((i,j,v) for (i,j),v in c.items() if v))

@cache
def merge(x,y):
    c = Counter({(i,j):v for i,j,v in x})
    c.update({(i,j):v for i,j,v in y})
    return key(c)

def dominates(x,y):
    return all(a >= b for a,b in zip(accumulate(x),accumulate(y)))

# Monomial coefficients by Macdonald horizontal-strip branching.
# A term key represents a product of (1-t^i u^j)^v.
@cache
def M(e,w,whittaker):
    if not dominates(e,w):
        return {}
    if e == w:
        return {():1}
    excess = w[-1]-e[-1]
    assert excess in (0,1)
    ans = Counter()
    for row in (range(len(e)-1) if excess else [-1]):
        f = list(e[:-1])
        fac = Counter()
        if row >= 0:
            f[row] -= 1
            if f[row] < e[row+1] or not dominates(f,w[:-1]):
                continue
            # R\C in the branching weight b_f/b_e: only this row
            # survives, and the removed last row covers columns 1..e[-1].
            for col in range(e[-1]+1,e[row]):
                a = e[row]-col
                l = sum(h >= col for h in e[row+1:])
                for i,j,v in ((a-1,l+1,1),(a+1,l,1),
                              (a,l,-1),(a,l+1,-1)):
                    if not whittaker or j == 0:
                        fac[i,j] += v
        z = key(fac)
        for t,c in M(tuple(f),w[:-1],whittaker).items():
            ans[merge(z,t)] += c
    return clean(ans)

@cache
def interval(s):
    alpha = (s+2,s+1,s,0)
    beta = (s+1,s+1,s,1)
    states = []
    for bits in product(range(2),repeat=3):
        b = (0,)+bits+(0,)
        e = tuple(alpha[i]+b[i]-b[i+1] for i in range(4))
        if min(e)>=0 and all(x>=y for x,y in zip(e,e[1:])):
            states.append(e)
    L = {}
    for e in sorted(states,reverse=True):
        z = Counter(M(alpha,e,True))
        for f,lf in L.items():
            if dominates(f,e):
                for v,c in M(f,e,False).items():
                    for w,d in lf.items():
                        z[merge(v,w)] -= c*d
        L[e] = clean(z)
    return L[beta]

def mul1(p,r):
    a = p+[0]*r
    for i,c in enumerate(p):
        a[i+r] -= c
    return a

def div1(p,r):
    a = p[:]
    for i in range(r,len(p)):
        a[i] += a[i-r]
    assert len(a)>r and not any(a[-r:]), ("inexact division",r)
    return a[:-r]

def coeffs(s,k):
    terms = Counter()
    for z,c in interval(s).items():
        v = Counter()
        for i,j,m in z:
            v[i+k*j] += m
        terms[tuple(sorted(clean(v).items()))] += c
    terms = [(dict(z),c) for z,c in terms.items() if c]
    common = {r:min(z.get(r,0) for z,c in terms)
              for r in set().union(*(z.keys() for z,c in terms))}
    num = []
    for z,c in terms:
        p = [c]
        for r,v in common.items():
            for _ in range(z.get(r,0)-v):
                p = mul1(p,r)
        num += [0]*max(0,len(p)-len(num))
        for i,v in enumerate(p):
            num[i] += v
    while num and not num[-1]:
        num.pop()
    if not num:
        return []
    # H_lambda times L_beta, including the full (1-t)^(-|lambda|).
    lam = (4,)+(3,)*(s-1)+(2,)
    total = Counter(common)
    for i,h in enumerate(lam):
        for j in range(1,h+1):
            total[k*(h-j)+1+sum(x>=j for x in lam[i+1:])] += 1
    total[1] -= sum(lam)
    for r,v in total.items():
        for _ in range(max(0,v)):
            num = mul1(num,r)
    for r,v in total.items():
        for _ in range(max(0,-v)):
            num = div1(num,r)
    return num

def first_band(s,k):
    p = [1]+[0]*(k-1)
    for i in range(1,s+1):
        p = mul1(p,i)[:k]
    for _ in range(3*s+1):
        p = list(accumulate(p))
    return p

def get(p,d):
    return p[d] if 0<=d<len(p) else 0

def test():
    count = pos = mismatch = gaps = 0
    for s in (1,2,3,4,5,6,8,12,16,24):
        for k in (1,2,5,11,23,61):
            p = coeffs(s,k)
            count += 1
            T = (3*s+4)*k
            nmu = (3*s*s+3*s+2)//2
            neg = next(((d,v) for d,v in enumerate(p) if v<0),None)
            if neg is not None:
                print("NEGATIVE",s,k,neg,flush=True)
                return
            pos += sum(v>0 for v in p)
            gaps += any(v==0 for v in p[k:])
            mismatch += (any(p[:k]) or p[k:2*k] != first_band(s,k)
                         or len(p)-1 != T+nmu or p[-1] != 1)
            if k==61:
                print("s,k",s,k,"support",next(i for i,v in enumerate(p) if v),len(p)-1,
                      "lower j=0..3",p[k:k+4],
                      "upper j=0..3",[get(p,T+j) for j in range(4)],
                      "last four",p[-4:],flush=True)
    print("polynomials, positive coefficients, gaps, endpoint/first-band mismatches:",
          count,pos,gaps,mismatch,flush=True)

    # A bulk test independent of the two measured edge bands. At x=s+2,
    # compare the exact order-2s finite difference with (2s)! times
    # the proposed spline value, and check one more difference is zero.
    for s in (1,2,3,4,5):
        x = s+2
        n = 2*s
        start = 6*s*s+12
        vals = [get(coeffs(s,k),x*k) for k in range(start,start+n+2)]
        for _ in range(n):
            vals = [b-a for a,b in zip(vals,vals[1:])]
        expected = factorial(s)*sum(
            w*(-1)**(u+v)*comb(s+1,u)*comb(s,v)*max(0,x-h-u-2*v)**n
            for h,w in ((1,1),(2,1),(3,2))
            for u in range(s+2) for v in range(s+1))
        print("bulk s,x,k0, differences, spline prediction:",
              s,x,start,vals,expected,flush=True)

test()
```
