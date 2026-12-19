```python
from collections import Counter
from itertools import product

def cells(shape):
    return {(i, j) for i, w in enumerate(shape, 1) for j in range(1, w + 1)}

def branches(mu, k, r):
    # Interlacing forces nu[0] >= mu[1] = k; the column evaluation kills nu[0] > k.
    assert mu[1] == k
    caps = [mu[i] - (mu + (0,))[i+1] for i in range(1, len(mu))]
    rem = r - (mu[0] - k)
    if rem < 0:
        return
    for ds in product(*(range(min(d, rem) + 1) for d in caps)):
        if sum(ds) == rem:
            yield tuple(x for x in (k,) + tuple(w-d for w, d in zip(mu[1:], ds)) if x)

def term(mu, nu, k):
    M, V = cells(mu), cells(nu)
    strip = M - V
    R, C = {i for i,j in strip}, {j for i,j in strip}
    assert len(C) == len(strip)
    e = Counter({1: -sum(mu)})
    # c_mu/c_nu times the monic branching weight. In R\C the factor
    # b_nu/b_mu replaces each c hook by its primed hook, in both shapes.
    for shape, S, sign in ((mu, M, 1), (nu, V, -1)):
        for i,j in S:
            a = shape[i-1] - j
            l = sum(w >= j for w in shape[i:])
            d = a+1+k*l if i in R and j not in C else a+k*(l+1)
            e[d] += sign
    v = 0
    for i,j in V:
        v += j-1
        e[k*i-j+1] += 1
    assert min(e) >= 1 and sum(e.values()) == 0
    return v, e

def mul_bin(p, d):
    out = p + [0]*d
    for i,x in enumerate(p):
        out[i+d] -= x
    return out

def div_bin(p, d):
    # Divide in Z[q] by 1-q^d; check every remainder coefficient.
    out = p[:]
    for i in range(d, len(out)):
        out[i] += out[i-d]
    assert len(out) > d and not any(out[-d:]), ("inexact division", d)
    return out[:-d]

def hook(mu, k, far=False, verbose=False):
    n = sum(mu)
    r = mu[0]-1 if far else mu[0]-k+1
    terms = []
    for size, sign in ((r,1), (r+1 if far else r-1,-1)):
        for nu in branches(mu,k,size):
            v,e = term(mu,nu,k)
            terms.append((sign,v,e))
            if verbose:
                print("branch (strip size, sign, nu, shift, binomial powers):",
                      size, sign, nu, v, sorted((d,b) for d,b in e.items() if b))
    keys = sorted(set().union(*(e.keys() for _,_,e in terms)))
    common = {d:min(e[d] for _,_,e in terms) for d in keys}
    total = []
    for sign,v,e in terms:
        p = [sign]
        for d in keys:
            for _ in range(e[d]-common[d]):
                p = mul_bin(p,d)
        if len(total) < len(p)+v:
            total.extend([0]*(len(p)+v-len(total)))
        for i,x in enumerate(p):
            total[i+v] += x
    while total and total[-1] == 0:
        total.pop()
    if not total:
        return [], len(terms)
    for d,b in common.items():
        for _ in range(b):
            total = mul_bin(total,d)
    for d,b in common.items():
        for _ in range(-b):
            total = div_bin(total,d)
    D = sum(w-j + k*(1+sum(y>=j for y in mu[i:]))-1
            for i,w in enumerate(mu,1) for j in range(1,w+1))
    v = next(i for i,x in enumerate(total) if x)
    assert len(total)-1+v == D and total[v:] == total[v:][::-1]
    if verbose:
        print("D, support endpoints, coefficients through floor(D/2), F(1):",
              D, (v,len(total)-1), total[v:D//2+1], sum(total))
    return total, len(terms)

hook((6,4,3),4,verbose=True)

families = [
    ("k+2,k,k-1", lambda k:(k+2,k,k-1)),
    ("k+2,k,2,1", lambda k:(k+2,k,2,1)),
    ("k+2,k,k-1,1", lambda k:(k+2,k,k-1,1)),
    ("k+2,k,k-1,2", lambda k:(k+2,k,k-1,2)),
    ("2k+1,k,k,2,1", lambda k:(2*k+1,k,k,2,1)),
    ("N,3,3,2,1", lambda N:(N,3,3,2,1)),
]
for idx,(name,make) in enumerate(families):
    far = idx == 5
    params = range(3,81) if far else range(4,25)
    negs = zeros = gaps = dips = pos = 0
    ends = []
    counts = set()
    for par in params:
        mu = make(par)
        k = 3 if far else par
        h = mu[0]-1 if far else mu[0]-k+2
        p,nt = hook(mu,k,far)
        counts.add(nt)
        if not p:
            zeros += 1
            continue
        v = next(i for i,x in enumerate(p) if x)
        if par in (params[0],params[-1]):
            ends.append((par,v,len(p)-1,p[v]))
        pos += sum(x>0 for x in p)
        gaps += sum(x==0 for x in p[v:])
        dips += int(any(p[i]>p[i+1] for i in range(v,(v+len(p)-1)//2)))
        for d,x in enumerate(p):
            if x<0:
                if not negs:
                    print("NEGATIVE mu,k,hook-first-part,d,value:",mu,k,h,d,x)
                negs += 1
    print(name, "range", (params[0],params[-1]), "branch counts", sorted(counts),
          "zero polynomials, negative coeffs, interior zeros, nonunimodal, positive coeffs:",
          (zeros,negs,gaps,dips,pos), "endpoint samples (parameter,lo,hi,leading):", ends)
```
