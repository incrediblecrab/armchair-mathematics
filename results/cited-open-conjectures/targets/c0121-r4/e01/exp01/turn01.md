```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, groupby
from math import comb, prod

T = ((0,2),(2,4),(0,4),(0,5),(5,7),(7,9),(5,9))
target = ((1,9),(2,8),(3,7),(4,6))
zero = (0,)*7

def cross(a,b,c,d):
    return a<c<b<d or c<a<d<b

@cache
def p(a,b):
    if a>b:
        return p(b,a)
    if b-a in (1,9):
        return {zero:1}
    if (a,b) in T:
        return {tuple(int(t==(a,b)) for t in T):1}
    j,c,d = next((j,c,d) for j,(c,d) in enumerate(T) if cross(a,b,c,d))
    out = Counter()
    for u,v in ((p(a,c),p(b,d)), (p(a,d),p(b,c))):
        for e,h in u.items():
            for f,k in v.items():
                g = tuple(x+y-int(i==j) for i,(x,y) in enumerate(zip(e,f)))
                out[g] += h*k
    return dict(out)

# Put the 05 exponent in the units digit. The bias is added once, after
# multiplication; the bound below rules out all carries in the biased key.
order = (3,0,1,2,4,5,6)
B = 64
bias = 32*sum(B**i for i in range(7))
factors = {}
for a in range(1,5):
    for b in range(6,10):
        D = p(a,b)
        assert all(4*abs(x)<32 for e in D for x in e)
        assert all(e[0]+e[1]+e[2]-e[4]-e[5]-e[6] ==
                   ((-1)**a+(-1)**b)//2 for e in D)
        factors[a,b] = {sum(e[j]*B**i for i,j in enumerate(order)):h
                        for e,h in D.items()}
        assert len(factors[a,b]) == len(D)

def multiply(D,E):
    out = {}
    for u,h in D.items():
        for v,k in E.items():
            w = u+v
            out[w] = out.get(w,0)+h*k
    return out

@cache
def prefix(A):
    return multiply(prefix(A[:-1]),factors[A[-1]]) if A else {0:1}

stats = [Counter() for _ in range(5)]
first = {}
def test(A):
    D = multiply(prefix(A[:-1]),factors[A[-1]]) if A else {0:1}
    assert sum(D.values()) == prod(sum(factors[t].values()) for t in A)
    s = Counter(products=1, terms=len(D))
    widest = None
    for fixed,grp in groupby(sorted(D), key=lambda k:(k+bias)//B):
        row = [((k+bias)%B-32,D[k]) for k in grp]
        lo,hi = row[0][0],row[-1][0]
        vals = [0]*(hi-lo+1)
        for q,h in row:
            vals[q-lo] = h
        s['slices'] += 1
        s['nonsingleton'] += int(lo<hi)
        s['max_width'] = max(s['max_width'],len(vals))
        gap = len(row)<len(vals)
        badlc = any(y*y<x*z for x,y,z in zip(vals,vals[1:],vals[2:]))
        mode = vals.index(max(vals))
        baduni = (any(vals[i]>vals[i+1] for i in range(mode)) or
                  any(vals[i]<vals[i+1] for i in range(mode,len(vals)-1)))
        for key,bad in [('gap',gap),('badlc',badlc),('baduni',baduni)]:
            s[key] += int(bad)
            if bad and key not in first:
                off = tuple(fixed//B**i%B-32 for i in range(6))
                first[key] = (A,off,lo,vals)
        if A==target and (widest is None or len(vals)>len(widest[-1])):
            off = tuple(fixed//B**i%B-32 for i in range(6))
            widest = (off,lo,vals)
    if A==target:
        print('target',dict(s),'widest (off05, first q, coefficients)',widest,flush=True)
    total = stats[len(A)]
    width = max(s.pop('max_width'),total['max_width'])
    total.update(s)
    total['max_width'] = width

test(target)
for k in range(5):
    # A compatible multiset is uniquely sorted with left endpoints increasing
    # weakly and right endpoints decreasing weakly, including shared endpoints.
    for left in combinations_with_replacement(range(1,5),k):
        for right in combinations_with_replacement(range(9,5,-1),k):
            A = tuple(zip(left,right))
            if A != target:
                test(A)
    assert stats[k]['products'] == comb(k+3,3)**2
    print('degree',k,dict(stats[k]),flush=True)
print('first failing slices (factors, off05, first q, coefficients):',first)
```
