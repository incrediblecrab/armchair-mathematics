```python
from collections import Counter
from functools import cache
from itertools import product
from time import monotonic

@cache
def strips(A):
    return tuple(tuple(i for i in v if i) for v in product(
        *(range(y, x+1) for x, y in zip(A, A[1:]+(0,)))))

@cache
def cells(A):
    return tuple((i, j, x-j, sum(y >= j for y in A[i+1:]))
                 for i, x in enumerate(A) for j in range(1, x+1))

@cache
def edge_factors(A, B):
    rows = {i for i, x in enumerate(A) if i >= len(B) or B[i] != x}
    cols = {j for i in rows for j in range((B[i] if i < len(B) else 0)+1, A[i]+1)}
    z = Counter()
    for shape, sign in ((A,1),(B,-1)):
        for i,j,a,l in cells(shape):
            prime = i in rows and j not in cols
            z[a+int(prime), l+int(not prime)] += sign
    return tuple((a,l,c) for (a,l),c in z.items() if c)

def chains(A,p,s):
    n = sum(A)
    b = n-p-s
    out = []
    for E in strips(A):
        H = n-sum(E)-p
        if H < 0:
            continue
        first = edge_factors(A,E)
        for V in strips(E):
            size = sum(V)
            L = max(0,s-sum(E)+size)
            if L <= H:
                q0 = sum(x*(x-1)//2 for x in V)
                sign = (-1)**(b+size)
                out.append((q0,H,L,sign,first,edge_factors(E,V)))
    return out

def full(A,p,s,k,pp):
    n = sum(A)
    b = n-p-s
    M = max(b,k*A[0]+len(A))
    rows = []
    low = None
    for q0,H,L,sign,ea,eb in pp:
        z = [0]*(M+1)
        for edge in (ea,eb):
            for a,l,c in edge:
                e = k*a+l
                assert 1 <= e <= M
                z[e] += c
        low = z.copy() if low is None else list(map(min,low,z))
        rows.append((k*q0,H,L,sign,z))

    # The common factor is prod_e (1-t^e)^low[e]. After its removal
    # every path is polynomial. Pack only this numerator, with a proved
    # digit bound: its coefficient l1 norm is <= 2*len(rows)*2^R.
    R = max(sum(z)-sum(low) for _,_,_,_,z in rows)
    w = R + (2*len(rows)).bit_length() + 2
    acc = 0
    degree_bound = 0
    for shift,H,L,sign,z in rows:
        term = 1
        deg = shift+H
        for e,(c,base) in enumerate(zip(z,low)):
            count = c-base
            if count:
                deg += e*count
                sh = w*e
                for _ in range(count):
                    term -= term << sh
        if L:
            term = (term << (w*(H-L+1)))-term
            term <<= w*(shift+L-1)
        else:
            term <<= w*(shift+H)
        acc += term if sign == 1 else -term
        degree_bound = max(degree_bound,deg)

    B = 1 << w
    mask = B-1
    a = []
    while acc:
        digit = acc & mask
        carry = digit >= B//2
        a.append(digit-B if carry else digit)
        acc = (acc >> w) + carry
    assert a and len(a)-1 <= degree_bound

    # Restore the common factor and (t;t)_b/(1-t)^n. Divide in Z[t],
    # checking the entire remainder rather than truncating at a predicted U.
    low[1] -= n
    for e in range(1,b+1):
        low[e] += 1
    for e,c in enumerate(low):
        for _ in range(max(0,c)):
            a.extend([0]*e)
            for i in range(len(a)-1,e-1,-1):
                a[i] -= a[i-e]
    for e,c in enumerate(low):
        for _ in range(max(0,-c)):
            for i in range(e,len(a)):
                a[i] += a[i-e]
            assert len(a)>e and not any(a[-e:]), (A,k,e,"nonzero remainder")
            del a[-e:]
    return a

allcounts = Counter()
for m in range(6,10):
    start = monotonic()
    A = tuple(range(m,0,-1))
    p = s = m-3
    b = sum(A)-p-s
    mu = (p,s)+(1,)*b
    pp = chains(A,p,s)
    for k in (m-1,m,m+1):
        a = full(A,p,s,k,pp)
        U = k*sum(x*(x-1)//2 for x in A) + sum(i*x for i,x in enumerate(mu))
        lo = next(i for i,x in enumerate(a) if x)
        hi = len(a)-1
        neg = [i for i,x in enumerate(a) if x<0]
        zeros = sum(x==0 for x in a)
        middle = (lo+hi)//2
        print("FULL",m,k,"paths",len(pp),"support hull",(lo,hi),"U",U,
              "endpoints",(a[lo],a[hi]),"interior zeros",zeros-lo,
              "negative",len(neg),"middle",(middle,a[middle]),
              "seconds",round(monotonic()-start,2),flush=True)
        assert hi <= U
        if neg:
            d = neg[0]
            print("CANDIDATE",A,mu,k,d,a[d],flush=True)
        if m==6:
            # Same (lambda,mu) as the r=3 overlap scan, v=19.
            print("REUSED m=6 j=2",k,[(21*k+h,a[21*k+h]) for h in range(k)],
                  flush=True)
        allcounts.update(tested_polynomials=1,positive=sum(x>0 for x in a),
                         negative=len(neg),zero=zeros+U-hi,
                         interior_zero=zeros-lo)
    edge_factors.cache_clear()
    strips.cache_clear()
    cells.cache_clear()
print("FULL SCAN TOTAL",dict(allcounts))
```
