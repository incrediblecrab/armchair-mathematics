```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate
from math import comb, factorial, lcm, prod
from time import monotonic

# Self-contained: no files or state from previous runs.
@cache
def parts(n, cap=None):
    if not n:
        return ((),)
    cap = min(n, n if cap is None else cap)
    return tuple((i,) + z for i in range(cap, 0, -1) for z in parts(n-i, i))

@cache
def cells(p):
    return tuple((i, j, x-1-j, sum(y > j for y in p[i+1:]))
                 for i, x in enumerate(p) for j in range(x))

@cache
def remove_vertical(p, k):
    if not k:
        return (p,)
    if len(p) < k:
        return ()
    j = p.count(p[0])
    return tuple(tuple(x for x in (p[0],)*(j-r) + (p[0]-1,)*r if x) + z
                 for r in range(min(k, j)+1) for z in remove_vertical(p[j:], k-r))

def interlaces(big, small):
    return (len(small) <= len(big) <= len(small)+1 and
            all(big[i] >= x >= (big[i+1] if i+1 < len(big) else 0)
                for i, x in enumerate(small)))

def pieri(old, new):
    # Coefficient of J_new in J_old * J_(r), as exponents of binomials.
    r = sum(new)-sum(old)
    changed = {j for i, x in enumerate(new)
               for j in range(old[i] if i < len(old) else 0, x)}
    f = Counter((k, 0) for k in range(1, r+1))
    for p, sign in ((old, 1), (new, -1)):
        for i, j, a, l in cells(p):
            f[(a+1, l) if j in changed else (a, l+1)] += sign
    return f

def fake(p):
    n = sum(p)
    hooks = [a+l+1 for _, _, a, l in cells(p)]
    h = comb(n, 2)-sum(k-1 for k in hooks)
    v = [1]+[0]*h
    for k in range(1, n+1):
        for i in range(h, k-1, -1):
            v[i] -= v[i-k]
    for k in hooks:
        for i in range(k, h+1):
            v[i] += v[i-k]
    return v

class Engine:
    def __init__(self, N):
        self.T = 2*N+1
        # (2.5): at most 2^n n! signed fillings per monomial.
        # Alternant extraction uses at most another n! such monomials.
        self.w = 8*((((2**N)*factorial(N)**2).bit_length()+2+7)//8)
        self.B = 1 << self.w
        self.J = {}

    def row(self, n):
        out = {}
        for p in parts(n):
            x = sum(c << (self.w*self.T*k) for k, c in enumerate(fake(p)) if c)
            for i, j, _, _ in cells(p):
                x = (x << (self.w*self.T*i)) - (x << (self.w*(self.T*j+1)))
            out[p] = x
        return out

    def product(self, old, r):
        # (3.12) and vertical-strip LR. Intermediate products are local.
        levels = [self.J[old]]
        m = sum(old)
        for h in range(1, r+1):
            out = {}
            for k in range(1, h+1):
                prev = levels[h-k]
                s = self.w*((h-k)*self.T+k)
                shifts = [self.w*self.T*j for j in range(h-k+1, h)]
                for p in parts(m+h):
                    x = sum(prev.get(z, 0) for z in remove_vertical(p, k))
                    if x:
                        x -= x << s
                        for j in shifts:
                            x -= x << j
                        out[p] = out.get(p, 0)+(x if k % 2 else -x)
            levels.append({p:x for p,x in out.items() if x})
        return levels[-1]

    def solve(self, mu, earlier):
        old, r = mu[:-1], mu[-1]
        pivot = pieri(old, mu)
        terms = [(1, Counter(), self.product(old, r))]
        for nu in earlier:
            if interlaces(nu, old):
                terms.append((-1, pieri(old, nu), self.J[nu]))
        den = Counter()
        for _, f, _ in terms:
            f.subtract(pivot)
            for z,k in f.items():
                if -k > den[z]:
                    den[z] = -k
        Q = sum(comb(x, 2) for x in mu)
        R = sum((i+1)*x for i,x in enumerate(mu))
        bits = self.w*(self.T*Q+R+1)
        mod = 1 << bits
        mask = mod-1
        out = {}
        for sign, f, V in terms:
            f.update(den)
            shifts = sorted(self.w*(self.T*a+b)
                            for (a,b),e in f.items() for _ in range(e)
                            if self.w*(self.T*a+b) < bits)
            for p,x in V.items():
                x &= mask
                for s in shifts:
                    x = (x-(x << s)) & mask
                out[p] = out.get(p, 0)+sign*x
        # Generic cancellation at q=B^T,t=B in the exact residue ring.
        # Every denominator is odd. Bounds from (2.5) recover J uniquely.
        shifts = []
        for (a,b),e in den.items():
            s = self.w*(self.T*a+b)
            while s < bits:
                shifts.extend([s]*e)
                s *= 2
        for p,x in out.items():
            x &= mask
            for s in shifts:
                x = (x+(x << s)) & mask
            out[p] = x-mod if x >= mod//2 else x
        return {p:x for p,x in out.items() if x}

    def level(self, n, three):
        self.J[(n,)] = self.row(n)
        order = sorted((p for p in parts(n) if 2 <= len(p) <= 2+three),
                       key=lambda p:(p[2] if len(p)==3 else 0, p[1]))
        earlier = [(n,)]
        for p in order:
            self.J[p] = self.solve(p, earlier)
            earlier.append(p)
        return earlier

    @cache
    def layout(self, mu):
        Q = sum(comb(x,2) for x in mu)
        R = sum((i+1)*x for i,x in enumerate(mu))
        L = self.T*Q+R+1
        bias = (((1 << (self.w*L))-1)//(self.B-1))*(self.B//2)
        return Q, R, L, bias

    def unpack(self, mu, x):
        if not x:
            return ()
        Q,R,L,bias = self.layout(mu)
        w = self.w//8
        raw = (x+bias).to_bytes(L*w, 'little')
        out = []
        for i in range(L):
            v = int.from_bytes(raw[i*w:i*w+w], 'little')-self.B//2
            if v:
                a,b = divmod(i, self.T)
                assert a <= Q and b <= R
                out.append((a,b,v))
        return out

@cache
def chi(p, rho):
    if not rho:
        return int(not p)
    beta = tuple(x+len(p)-1-i for i,x in enumerate(p))
    ans = 0
    for b in beta:
        y = b-rho[0]
        if y >= 0 and y not in beta:
            v = sorted((set(beta)-{b})|{y}, reverse=True)
            nu = tuple(x for i,z in enumerate(v) if (x:=z+i+1-len(v)))
            ans += (-1)**sum(y<z<b for z in beta)*chi(nu, rho[1:])
    return ans

def gram_check(E, n, order):
    # At (2,3) the triangular vector times the (1.1) scalar is uniquely
    # determined by its orthogonality to every earlier Schur function.
    ps = parts(n)[::-1]
    M = [[chi(lam,rho) for rho in ps] for lam in ps]
    W = []
    for rho in ps:
        z = prod(k**m*factorial(m) for k,m in Counter(rho).items())
        W.append(Fraction(prod(1-2**r for r in rho), z*prod(1-3**r for r in rho)))
    D = lcm(*(x.denominator for x in W))
    W = [int(x*D) for x in W]
    for mu in order:
        row = [sum(v*2**a*3**b for a,b,v in E.unpack(mu,E.J[mu].get(p,0)))
               for p in ps]
        i = ps.index(mu)
        assert not any(row[i+1:]), mu
        assert row[i] == prod(1-2**a*3**(l+1) for _,_,a,l in cells(mu)), mu
        u = [w*sum(row[j]*M[j][k] for j in range(i+1)) for k,w in enumerate(W)]
        assert all(sum(x*y for x,y in zip(u,M[j])) == 0 for j in range(i)), mu
    return len(order)*len(ps)

def normalize(poly, n, d):
    if not poly:
        return 0,[]
    terms = [(a-d*b,v) for a,b,v in poly]
    low = min(j for j,_ in terms)
    v = [0]*(1+max(j for j,_ in terms)-low)
    for j,c in terms:
        v[j-low] += c
    if not any(v):
        return 0,[]
    for _ in range(n):
        v = list(accumulate(v))
        assert v.pop() == 0
    if n%2:
        v = [-x for x in v]
    i = next(i for i,x in enumerate(v) if x)
    while not v[-1]:
        v.pop()
    return low+i,v[i:]

def scan(E,n,order):
    counts = Counter()
    for mu in order:
        if len(mu)!=3:
            continue
        Q,R,_,_ = E.layout(mu)
        for lam in parts(n):
            L = len(lam)
            if L < 3 or n-L < 5:
                continue
            d0 = max((x+L-i-1)//(L-i) for i,x in enumerate(mu))
            poly = E.unpack(mu,E.J[mu].get(lam,0))
            if not poly:
                counts[mu[-1],'zero'] += 2*n-d0+1
                continue
            for d in range(d0,2*n+1):
                lo,v = normalize(poly,n,d)
                if v:
                    if min(v)<0:
                        i = next(i for i,x in enumerate(v) if x<0)
                        print("NEGATIVE: mu, lambda, d, Laurent exponent, coefficient:",
                              mu,lam,d,lo+i,v[i],flush=True)
                        print("Generic numerator (q-degree,t-degree,coefficient):",poly,flush=True)
                        raise SystemExit
                    assert 2*lo+len(v)-1 == Q-d*R-n and v == v[::-1], (mu,lam,d)
                    counts[mu[-1],'nonzero'] += 1
                    counts[mu[-1],'positive powers'] += len(v)-v.count(0)
                else:
                    counts[mu[-1],'zero'] += 1
                if (mu,lam,d)==((7,4,2),(3,3,2,2,1,1,1),1):
                    widths = [l+1-a for _,_,a,l in cells(lam)]
                    ref = [1]
                    for s in widths:
                        assert s>0
                        h = [0]*(len(ref)+s-1)
                        for j,x in enumerate(ref):
                            for k in range(s):
                                h[j+k] += x
                        ref = h
                    assert lo == -13 and v == ref
                    print("Benchmark",mu,lam,d,"lo",lo,"widths",sorted(widths),
                          "normalized coefficients",v,flush=True)
    return sorted(counts.items())

start = monotonic()
E = Engine(16)
checks = 0
for n in range(1,17):
    three = (n<=10 or n>=13)
    order = E.level(n,three)
    if n<=10:
        checks += gram_check(E,n,order)
    if n==10:
        print("Independent exact (2.1) Schur-coordinate checks at (q,t)=(2,3):",
              checks,flush=True)
    if n>=13:
        print("n",n,scan(E,n,order),"seconds",round(monotonic()-start,1),flush=True)
    for mu in order:
        if len(mu)==3:
            del E.J[mu]
```
