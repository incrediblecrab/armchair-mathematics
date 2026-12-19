```python
from collections import Counter
from functools import cache
from itertools import product

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def addto(a, b, sign=1):
    if len(a) < len(b):
        a.extend([0] * (len(b) - len(a)))
    for i, x in enumerate(b):
        a[i] += sign * x

def mul(a, b):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    terms = [(i, x) for i, x in enumerate(a) if x]
    for j, y in enumerate(b):
        if y:
            for i, x in terms:
                out[i+j] += x*y
    return trim(out)

def times_bin(a, h, prec=None):
    if not a:
        return []
    n = len(a) + h
    if prec is not None:
        n = min(n, prec)
    b = a[:] + [0] * (n - len(a))
    for i in range(n-h):
        b[i+h] -= a[i]
    return trim(b)

def over_bin(a, h, prec=None):
    if not a:
        return []
    if prec is None:
        b = a[:]
        for i in range(h, len(b)):
            b[i] += b[i-h]
        assert len(b) > h and not any(b[-h:]), ("inexact division", h)
        return trim(b[:-h])
    b = a[:] + [0] * (prec-len(a))
    for i in range(h, prec):
        b[i] += b[i-h]
    return trim(b)

def factors(a, exps, prec=None):
    for h, e in exps:
        for _ in range(max(0, e)):
            a = times_bin(a, h, prec)
    for h, e in exps:
        for _ in range(max(0, -e)):
            a = over_bin(a, h, prec)
    return a

def partitions(n, w, r):
    if not n:
        yield ()
    elif r:
        for j in range(min(n,w), 0, -1):
            for tail in partitions(n-j, j, r-1):
                yield (j,) + tail

def dominates(a, b):
    if len(a) > len(b):
        return False
    s = 0
    for x, y in zip(a,b):
        s += x-y
        if s < 0:
            return False
    return True  # arguments have equal size

def stat(a):
    return sum(i*x for i,x in enumerate(a))

def Q(a):
    return sum(x*(x-1)//2 for x in a)

def comp(a, w, r):
    return tuple(w-x for x in reversed(a+(0,)*(r-len(a))) if x<w)

@cache
def hooks(a):
    return {(i,j): (row-1-j, sum(y>j for y in a[i+1:]))
            for i,row in enumerate(a) for j in range(row)}

def hook_exps(a, k):
    return Counter(k*arm+leg+1 for arm,leg in hooks(a).values())

@cache
def strips(a, d):
    below = a[1:] + (0,)
    return tuple(tuple(x-y for x,y in zip(a,rm) if x>y)
                 for rm in product(*(range(min(d,x-z)+1)
                                     for x,z in zip(a,below)))
                 if sum(rm)==d)

@cache
def edge(a, b, k):
    # Horizontal-strip monic branching: product b_b(s)/b_a(s)
    # over changed rows outside changed columns. k=0 denotes q=0.
    pad = b+(0,)*(len(a)-len(b))
    cols = {j for i,x in enumerate(a) for j in range(pad[i],x)}
    ex = Counter()
    for (i,j),(arm,leg) in hooks(b).items():
        if j in cols or a[i]==pad[i]:
            continue
        A,L = hooks(a)[i,j]
        if k:
            ex[k*arm+leg+1] += 1
            ex[k*(arm+1)+leg] -= 1
            ex[k*(A+1)+L] += 1
            ex[k*A+L+1] -= 1
        else:
            if arm==0:
                ex[leg+1] += 1
            if A==0:
                ex[L+1] -= 1
    return tuple((h,e) for h,e in ex.items() if e)

def brancher(k, prec):
    @cache
    def mon(a, wt):
        if a==wt:
            return [1]
        if not dominates(a,wt):
            return []
        ans = []
        for b in strips(a,wt[0]):
            p = mon(b,wt[1:])
            if p:
                addto(ans, factors(p,edge(a,b,k),prec))
        return trim(ans)
    return mon

HL = brancher(0,None)

def specialize(p, K, k):
    out = [0]*len(p)  # k <= K
    for i,x in enumerate(p):
        if x:
            u,v = divmod(i,K)
            out[k*u+v] += x
    return trim(out)

def scan(w,r):
    n = 14
    s = (w,w)+(1,)*(r-3)
    sc = comp(s,w,r)
    shapes = [a for a in partitions(n,w,r) if dominates(s,a)]
    targets = [a for a in shapes if len(a)==r and a[0]<w]
    assert len(targets)==sum(len(a)==r for a in partitions(n,w-1,r))
    # Kronecker encoding q=t^K. For F_{s,a}, deg_t <= n+stat(a),
    # deg_q <= Q(s), so the entire bivariate polynomial is recovered.
    K = 1+n+max(map(stat,shapes))
    prec = K*(Q(s)+1)+4
    mac = brancher(K,prec)
    c = tuple(hook_exps(s,K).items())
    F = {}
    for a in shapes:
        p = factors(mac(s,a),c,prec)
        assert len(p)-1 <= K*Q(s)+n+stat(s)
        for b, f in F.items():
            if dominates(b,a):
                addto(p,mul(f,HL(b,a)),-1)
        p = trim(p)
        assert all(i//K<=Q(s) and i%K<=n+stat(a)
                   for i,x in enumerate(p) if x)
        F[a] = p
    assert F[s]==factors([1],c)
    mac.cache_clear()

    count = pos = neg = holes = nonunit = zero = double = 0
    first = None
    for k in range(2,25,2):
        ratio = hook_exps(sc,k)
        ratio.subtract(hook_exps(s,k))
        # Convert the ratio of [h]'s to powers of (1-t^h).
        ratio[1] -= sum(ratio.values())
        for a in targets:
            ac = comp(a,w,r)
            seed = specialize(F[a],K,k)
            for _ in range(n):
                seed = over_bin(seed,1)
            if (w,r)==(6,5):
                assert sum((-1)**i*x for i,x in enumerate(seed))==0
                assert sum(i*(-1)**(i-1)*x for i,x in enumerate(seed) if i)==0
                double += 1
            p = factors(seed,tuple(ratio.items()))
            assert len(p)-1 <= k*Q(sc)+stat(ac)
            count += 1
            if not p:
                zero += 1
                continue
            lo = next(i for i,x in enumerate(p) if x)
            hi = len(p)-1
            pos += sum(x>0 for x in p)
            neg += sum(x<0 for x in p)
            holes += p[lo:].count(0)
            nonunit += (p[lo]!=1 or p[hi]!=1)
            if first is None and min(p)<0:
                d = next(i for i,x in enumerate(p) if x<0)
                first = (s,a,sc,ac,k,d,p[d])
            if a==(4,3,3,2,2) and w==6 and k in (2,24):
                mid = (lo+hi)//2
                print("benchmark",sc,ac,"k",k,"support endpoints",lo,hi,
                      "endpoint coefficients",p[lo],p[hi],"A",mid,p[mid],
                      "C(1)",sum(p),flush=True)
    print("rectangle",w,r,"source",sc,"targets",len(targets),"quotients",count,
          "positive coefficients",pos,"negative coefficients",neg,
          "internal zeros",holes,"zero polys",zero,"nonunit endpoint polys",nonunit,
          "double-root checks",double,"first negative",first,flush=True)

for w,r in ((6,5),(5,7),(4,9)):
    scan(w,r)
```
