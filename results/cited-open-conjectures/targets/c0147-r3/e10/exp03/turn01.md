```python
from collections import Counter
from functools import cache
from math import comb, prod

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def addto(a, b, sign=1):
    if len(a) < len(b):
        a.extend([0] * (len(b) - len(a)))
    for i, x in enumerate(b):
        a[i] += sign * x

def conv(a, b):
    if not a or not b:
        return []
    if len(a) > len(b):
        a, b = b, a
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] += x*y
    return c

def divexact(a, b):
    assert b and b[-1]
    if not a:
        return []
    u = a[:]
    assert len(u) >= len(b)
    v = [0] * (len(u) - len(b) + 1)
    nz = [(j, x) for j, x in enumerate(b) if x]
    for i in reversed(range(len(v))):
        x, r = divmod(u[i+len(b)-1], b[-1])
        assert r == 0, ("nonintegral quotient", i, r)
        v[i] = x
        if x:
            for j, y in nz:
                u[i+j] -= x*y
    assert not any(u), "nonzero polynomial remainder"
    return trim(v)

def mul_qnums(a, factors):
    if not a:
        return []
    for v, count in sorted(factors.items()):
        assert count >= 0
        if v == 1:
            continue
        for _ in range(count):
            out = []
            s = 0
            for i in range(len(a)+v-1):
                if i < len(a):
                    s += a[i]
                if i >= v:
                    s -= a[i-v]
                out.append(s)
            a = out
    return a

def L(shape, k):
    return Counter(a-j+k*(1+sum(x >= j for x in shape[i+1:]))
                   for i, a in enumerate(shape) for j in range(1, a+1))

def plusbox(nu, r):
    v = list(nu) + [0]
    v[r] += 1
    return tuple(x for x in v if x)

def pieri_w(nu, r, k):
    xi = plusbox(nu, r)
    col = xi[r]
    w = L(nu, k)
    w.subtract(L(xi, k))
    for i in range(r):
        arm = nu[i] - col
        leg = sum(x >= col for x in nu[i+1:])
        w.update([arm+k*(leg+2), arm+1+k*leg])
        w.subtract([arm+1+k*(leg+1), arm+k*(leg+1)])
    w.pop(1, None)
    return w

def corners(lam):
    return [tuple(x for x in lam[:i]+(v-1,)+lam[i+1:] if x)
            for i, v in enumerate(lam)
            if i+1 == len(lam) or v > lam[i+1]]

def dim(s, r):
    t = s+(0,)*(r-len(s))
    return (prod(t[i]-t[j]+j-i for j in range(r) for i in range(j))
            // prod(j-i for j in range(r) for i in range(j)))

def experiment(k, nu, lam, param):
    tau = corners(lam)
    sib = [plusbox(nu, r) for r in (0, 1)]
    mu = plusbox(nu, 2)
    assert sum(mu) == sum(lam)
    gmax = max(a-b for a,b in [nu]+sib)
    # Bound every coefficient BEFORE decoding the signed Kronecker projection:
    # s_theta(1^(2k)) * h_gap(1^(2k)) * ||Delta||_1.
    bound = (max(dim(t, 2*k) for t in [nu,lam]+tau+sib)
             * comb(gmax+2*k-1, 2*k-1) * 4**k)
    bits = bound.bit_length()+2
    B = 1 << bits
    mask = B-1

    @cache
    def D(j, r):
        if j == 0 or r == 1:
            return 1
        return D(j,r-1) + (D(j-1,r) << ((r-1)*bits))

    @cache
    def h(j):
        return [D(u,k)*D(j-u,k) for u in range(j+1)]

    @cache
    def schur(t):
        # z coefficients of s_t(A+zA), evaluated at q=B, A=(1,...,q^(k-1)).
        t = t+(0,)*(2*k-len(t))
        f = t[-1]
        zshift = k*f
        t = tuple(v-f for v in t)
        w = t[0]
        comp = tuple(w-v for v in reversed(t))
        if sum(comp) < sum(t):
            zshift += k*w-sum(comp)
            t = comp
        t = tuple(v for v in t if v)
        length = len(t)
        @cache
        def jt(cols):
            if not cols:
                return [1]
            i = len(cols)-1
            out = []
            for pos, j in enumerate(cols):
                u = t[i]+j-i
                if u >= 0:
                    minor = jt(cols[:pos]+cols[pos+1:])
                    addto(out, conv(h(u),minor), (-1)**((i+pos)%2))
            return trim(out)
        s = jt(tuple(range(length)))
        jt.cache_clear()
        ans = [0]*zshift+[v << (bits*(k-1)*zshift) for v in s]
        assert all(v >= 0 for v in ans)
        return ans

    delta = {0:1}
    for v in range(k):
        for step in (1,-1):
            new = delta.copy()
            for u, x in delta.items():
                new[u+step] = new.get(u+step,0) - (x << (bits*v))
            delta = new

    @cache
    def kernel(eta):
        a,b = eta
        g = a-b
        weights = Counter()
        for j, x in enumerate(h(g)):
            for u, y in delta.items():
                weights[b+j-u] += x*y
        return weights

    @cache
    def projection(eta, theta):
        assert sum(eta) == sum(theta)
        s = schur(theta)
        val = sum(v*s[i] for i,v in kernel(eta).items() if 0 <= i < len(s))
        coeff = []
        while val:
            u = val & mask
            if u > B//2:
                u -= B
            assert abs(u) <= bound
            coeff.append(u)
            val = (val-u) >> bits
        return coeff

    def two(eta, theta):
        # Orthogonal two-variable constant term; the diagonal ratio fixes monicity.
        den = projection(eta,eta)
        assert den
        return divexact(mul_qnums(projection(eta,theta), L(eta,k)), den)

    par = []
    for t in tau:
        addto(par, two(nu,t))
    sibling_polys = [two(x,lam) for x in sib]
    ws = [pieri_w(nu,r,k) for r in range(3)]
    weights = [Counter(),ws[0].copy(),ws[1].copy()]
    for weight in weights:
        weight.subtract(ws[2])
    clear = Counter()
    for weight in weights:
        for i,v in weight.items():
            clear[i] = max(clear[i],-v)
    signed = []
    for sign, p, weight in zip((1,-1,-1),[par]+sibling_polys,weights):
        weight.update(clear)
        signed.append([sign*x for x in mul_qnums(p,weight)])
    num = []
    for p in signed:
        addto(num,p)
    answer = divexact(trim(num), mul_qnums([1],clear))
    H = sum((i-1)*v for i,v in L(mu,k).items())
    full = answer+[0]*(H+1-len(answer))
    assert len(full) == H+1 and full == full[::-1]
    nz = [i for i,v in enumerate(full) if v]
    neg = [(i,v) for i,v in enumerate(full) if v < 0]
    print("case",k,param,"H",H,"support", (nz[0],nz[-1]) if nz else None,
          "edge",full[nz[0]:nz[0]+3] if nz else [],
          "positive",sum(v>0 for v in full),"zero",full.count(0),
          "negative",len(neg), "first_negative",neg[:1],flush=True)
    if (k,param) in [(2,2),(5,3),(3,12)]:
        def entry(p,d):
            return p[d] if d < len(p) else 0
        first = next((d for d in range(H+1) if any(entry(p,d) for p in signed)),None)
        print("checkpoint",mu,lam,"center",H//2,full[H//2],
              "first cleared numerator contributions",
              (first,[entry(p,first) for p in signed]) if first is not None else None,
              "sibling onsets",[next((i for i,v in enumerate(p) if v),None)
                                for p in sibling_polys],flush=True)
    for fun in (D,h,schur,kernel,projection):
        fun.cache_clear()

def case(k,v):
    if k == 2:
        experiment(k,(6*v,4*v),(4*v,3*v,3*v,1),v)
    elif k == 3:
        experiment(k,(3*v+2,3*v),(v+2,v+1,v,v,v,v),v)
    else:
        m = (9*v+3)//2
        experiment(k,(m,m-1),(v+1,)*3+(v,)*6,v)

for k,v in ([(2,2),(5,3)]+[(2,n) for n in range(3,7)]
            +[(3,n) for n in range(2,13)]+[(5,5),(5,7)]):
    case(k,v)
```
