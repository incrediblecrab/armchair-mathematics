```python
from collections import Counter
from functools import cache
from itertools import accumulate, product

# Integer polynomials, lowest degree first. The zero polynomial is [].
def trim(p):
    while p and not p[-1]:
        p.pop()
    return p

def add(p, q, sign=1):
    r = p[:] + [0] * max(0, len(q) - len(p))
    for j, v in enumerate(q):
        r[j] += sign * v
    return trim(r)

def mul(p, q):
    if not p or not q:
        return []
    if len(q) > len(p):
        p, q = q, p
    r = [0] * (len(p) + len(q) - 1)
    for j, v in enumerate(q):
        if v:
            for i, u in enumerate(p):
                r[i+j] += u*v
    return trim(r)

def binmul(p, h):  # multiply by 1-t^h
    if not p:
        return []
    r = p[:] + [0]*h
    for i, x in enumerate(p):
        r[i+h] -= x
    return r

def bindiv(p, h):
    if not p:
        return []
    r = p[:]
    for i in range(h, len(r)):
        r[i] += r[i-h]
    assert len(r) > h and not any(r[-h:]), ("binomial remainder", h)
    return r[:-h]

def divmonic(p, q):
    assert q[-1] == 1
    r = p[:]
    s = [0] * max(0, len(p)-len(q)+1)
    for i in reversed(range(len(s))):
        s[i] = v = r[i+len(q)-1]
        for j, u in enumerate(q):
            r[i+j] -= v*u
    assert not any(r), "nonzero complement-division remainder"
    return trim(s)

def dom(p, w):
    return sum(p) == sum(w) and all(sum(p[:i]) >= sum(w[:i])
                                    for i in range(1, len(w)+1))

@cache
def hooks(p, k):
    return tuple(k*(v-j) + 1 + sum(x >= j for x in p[i+1:])
                 for i,v in enumerate(p) for j in range(1,v+1))

@cache
def diagonal(p, k):
    r = [1]
    if k is not None:
        for h in hooks(p,k):
            r = mul(r, [1]*h)
    return r

@cache
def children(p, r):
    ranges = [range(y,x+1) for x,y in zip(p,p[1:]+(0,))]
    return tuple(tuple(x for x in c if x) for c in product(*ranges)
                 if sum(c) == sum(p)-r)

@cache
def weight(p, c, k):
    # Macdonald branching psi_{p/c}: product of b_c/b_p on R minus C.
    # For numerical k also include the normalized hook quotient H_p/H_c.
    e = Counter()
    if k is not None:
        e.update(hooks(p,k))
        e.subtract(hooks(c,k))
        e[1] -= sum(p)-sum(c)
    v = c + (0,)*(len(p)-len(c))
    cols = {j for x,y in zip(p,v) for j in range(y+1,x+1)}
    for i,y in enumerate(c):
        if y == p[i]:
            continue
        for j in range(1,y+1):
            if j in cols:
                continue
            for shape, sign in ((c,1),(p,-1)):
                arm = shape[i]-j
                leg = sum(x >= j for x in shape[i+1:])
                if k is None:  # q=0, not q=t^0
                    if arm == 0:
                        e[leg+1] += sign
                else:
                    e[k*arm+leg+1] += sign
                    e[k*(arm+1)+leg] -= sign
    return tuple((h,s) for h,s in e.items() if s)

@cache
def mono(p, w, k):
    # [x^w]F_p for integer k; [x^w]P_p(0,t) for k=None.
    if p == w:
        return diagonal(p,k)
    if not w or not dom(p,w):
        return []
    terms, den = [], Counter()
    for c in children(p,w[-1]):
        f = mono(c,w[:-1],k)
        if f:
            e = dict(weight(p,c,k))
            terms.append((f,e))
            for h,s in e.items():
                if s < 0:
                    den[h] = max(den[h],-s)
    result = []
    for f,e in terms:
        for h in e.keys() | den.keys():
            for _ in range(e.get(h,0)+den[h]):
                f = binmul(f,h)
        result = add(result,f)
    for h,s in den.items():
        for _ in range(s):
            result = bindiv(result,h)
    return result

def parts(n, bound, slots):
    if n == 0:
        yield ()
    elif slots:
        for x in range(min(n,bound),0,-1):
            for tail in parts(n-x,x,slots-1):
                yield (x,)+tail

def triangular(p, target, k):
    row = {}
    for w in parts(sum(p),p[0],5):  # descending lex extends dominance
        if not (dom(p,w) and dom(w,target)):
            continue
        v = mono(p,w,k)
        for u, known in row.items():
            if dom(u,w):
                v = add(v,mul(known,mono(u,w,None)),-1)
        row[w] = v
    return row[target]

def constant_term(p, mu, k):
    # Simple-root coordinates of alpha-mu for [z^alpha]F_p.
    cap = tuple(x-y for x,y in zip(accumulate(p+(0,)*(5-len(p))),
                                   accumulate(mu)))[:4]
    kernel = {(0,0,0,0): [1]}
    for i in range(4):
        for j in range(i+1,5):
            out = dict(kernel)
            for u, v in kernel.items():
                for h in range(1,1+min(cap[b]-u[b] for b in range(i,j))):
                    idx = tuple(x+h*(i <= b < j) for b,x in enumerate(u))
                    # [y^h](1-y)/(1-ty) = (t-1)t^(h-1).
                    term = [0]*(h-1) + binmul(v,1)
                    out[idx] = add(out.get(idx,[]),term,-1)
            kernel = out
    by_shape = {}
    for u,v in kernel.items():
        u = (0,)+u+(0,)
        alpha = [mu[i]+u[i+1]-u[i] for i in range(5)]
        if min(alpha) < 0:
            continue
        s = tuple(sorted((x for x in alpha if x),reverse=True))
        if dom(p,s):
            by_shape[s] = add(by_shape.get(s,[]),v)
    ans = []
    for s,v in by_shape.items():
        if v:
            ans = add(ans,mul(mono(p,s,k),v))
    return ans

for a in (6,7,8):
    rho, tau = (a,a,1,1), (a-2,a-2,2,2,2)
    lam, mu = (a,a-1,a-1), (a-2,a-2,a-2,2,2)
    for k in (2,4,8):
        A = triangular(rho,tau,k)
        numerator = A
        for j in range(1,a-1):
            numerator = mul(numerator,[1]*(k*j+3))
        L = k*(a-1)+4
        C = divmonic(numerator,mul([1]*L,[1,1]))
        direct = constant_term(lam,mu,k)
        assert direct == C, ("five-variable extraction disagrees",a,k)
        ev = sum((-1)**i*v for i,v in enumerate(C))
        assert sum((-1)**i*v for i,v in enumerate(A)) == 0
        assert sum((-1)**i*i*v for i,v in enumerate(A)) == 0
        assert sum((-1)**i*i*(i-1)*v for i,v in enumerate(A)) == L*ev
        low = next(i for i,v in enumerate(C) if v)
        neg = next(((i,v) for i,v in enumerate(C) if v < 0),None)
        mid = (low+len(C)-1)//2
        print(dict(a=a,k=k,interval=(low,len(C)-1),bottom=C[low:low+4],
                   top=C[-1],positive=sum(x>0 for x in C),
                   negative=sum(x<0 for x in C),first_negative=neg,
                   middle=(mid,C[mid]),at_minus_one=ev,
                   remainder=0,direct_match=True),flush=True)
        mono.cache_clear()
        weight.cache_clear()
```
