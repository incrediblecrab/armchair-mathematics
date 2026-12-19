```python
from collections import Counter
from itertools import permutations
import numpy as np

def trim(a):
    end = len(a)
    while end and not a[end-1]:
        end -= 1
    return a[:end]

def add(a, b, shift=0, scale=1):
    if not len(b) or not scale:
        return a
    z = np.zeros(max(len(a), len(b)+shift), dtype=object)
    z[:len(a)] = a
    z[shift:shift+len(b)] += scale*b
    return trim(z)

one = np.array([1], dtype=object)
zero = one[:0]

def bracket_mul(a, r):
    return add(a, a, r, -1)[:-1].cumsum() if len(a) else a

def divide_sparse(a, den):
    den = {e:c for e,c in den.items() if c}
    d = max(den)
    lead = den.pop(d)
    assert abs(lead) == 1
    r = list(a)
    b = [0]*max(0, len(r)-d)
    for i in reversed(range(len(b))):
        b[i] = v = r[i+d]*lead
        if v:
            for e,c in den.items():
                r[i+e] -= c*v
    assert not any(r[:d]), "nonexact Macdonald eigenvector division"
    return trim(np.array(b, dtype=object))

def dominates(a,b):
    return a[0]>=b[0] and a[2]<=b[2]  # same size, three variables

delta = (2,1,0)
alternant = [(e, (-1)**sum(e[i]<e[j] for i in range(3) for j in range(i+1,3)))
             for e in permutations(delta)]

def psi(outer, inner):
    # Hall-Littlewood horizontal-strip branching weight.
    f = one
    for i,m in Counter(inner).items():
        if i and outer.count(i) == m-1:
            f = add(f,f,m,-1)
    return f

def hall_monomial(a,b):
    f = zero
    for v in range(a[2],a[1]+1):
        u = b[0]+b[1]-v
        if a[0]>=u>=a[1] and u>=b[0]>=v:
            p = (u,v,0)
            f = add(f,np.convolve(psi(a,p),psi(p,(b[0],0,0))))
    return f

def direct(lam, mu, k):
    n = sum(lam)
    lam = tuple(lam)+(0,)*(3-len(lam))
    mu = tuple(mu)+(0,)*(3-len(mu))
    shapes = sorted(((u,n-u-v,v) for u in range(n+1) for v in range(n-u+1)
                     if u>=n-u-v>=v and dominates(lam,(u,n-u-v,v))
                     and dominates((u,n-u-v,v),mu)), reverse=True)
    rhs = {a:zero for a in shapes}
    eig = lambda a: Counter(k*a[i]+delta[i] for i in range(3))
    E = eig(lam)
    mono = {}
    for a in shapes:
        if a == lam:
            f = one
            for i,r in enumerate(a):
                for c in range(1,r+1):
                    f = bracket_mul(f, k*(r-c)+sum(x>=c for x in a[i+1:])+1)
        else:
            den = E.copy()
            den.subtract(eig(a))
            f = divide_sparse(rhs[a],den)
        mono[a] = f

        # Multiply the first Macdonald difference-operator equation by
        # the Vandermonde. Read [x^(b+delta)] on both sides.
        links = {}
        for v in set(permutations(a)):
            for e,sgn in alternant:
                b = tuple(v[i]+e[i]-delta[i] for i in range(3))
                if b not in rhs or b == a:
                    continue
                assert dominates(a,b)
                p = links.setdefault(b,Counter())
                for i in range(3):
                    p[k*v[i]+e[i]] += sgn
                for d,m in E.items():
                    p[d] -= sgn*m
        for b,p in links.items():
            for d,c in p.items():
                rhs[b] = add(rhs[b],f,d,c)

    # Invert the monic Hall-Littlewood-to-monomial matrix.
    coord = mono.copy()
    for i,a in enumerate(shapes):
        assert np.array_equal(hall_monomial(a,a),one)
        for b in shapes[i+1:]:
            if dominates(a,b):
                h = hall_monomial(a,b)
                if len(h) and len(coord[a]):
                    coord[b] = add(coord[b],np.convolve(coord[a],h),scale=-1)
    return coord[mu]

for mu in ((5,5,5),(40,20,1)):
    k = 5
    n = sum(mu)
    s = n-1
    f = direct((s,1),mu,k)
    r = direct((n,),mu,k)
    corners = zero
    for i,x in enumerate(mu):
        if i+1 == len(mu) or x>mu[i+1]:
            nu = mu[:i]+(x-1,)+mu[i+1:]
            corners = add(corners,bracket_mul(direct((s,),nu,k),mu.count(x)))
    pos_term = bracket_mul(corners,k*s+1)
    assert np.array_equal(bracket_mul(f,k*s),add(pos_term,r,scale=-1))
    loc = np.flatnonzero(f)
    lo, hi = int(loc[0]), int(loc[-1])
    print("DIRECT", (s,1), mu, "k", k, "support", (lo,hi),
          "min on support interval", min(f[lo:hi+1]),
          "edge coefficients", f[lo], f[hi],
          "Pieri identity: exact in every degree", flush=True)
    if n==15:
        print("seed middle", f[267], "sum",sum(f), flush=True)
        assert f[267]==2704706286127794 and sum(f)==280710192076554240
    else:
        print("size 61 at d=110: positive term, row, quotient",
              pos_term[110],r[110],f[110], flush=True)
        assert (pos_term[110],r[110],f[110])==(290764768372,1,248006057091)
```
