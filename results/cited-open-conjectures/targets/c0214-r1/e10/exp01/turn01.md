```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="corner_kernel_", dir="."))
print("workspace:", work, flush=True)
src = r'''
from functools import cache
from math import comb, factorial
from itertools import combinations
from fractions import Fraction

class Corner:
    def __init__(self, w, max_cells):
        self.w = w
        self.s = s = w + 1
        self.e = 1 << (w - 1)
        units = sum(1 << (s*i) for i in range(w))
        self.guard = units << w
        self.pad = self.guard - units
        # Signed Kronecker encoding of the ordinary monomial coefficients.
        # For m cells their l1 norm is at most 4^(m-1)(m-1)!:
        # induction gives the multiplier 3*sum_{k>=1} 4^(-k)/k! < 1.
        self.bits = (factorial(max_cells) << (2*max_cells)).bit_length() + 2
        self.base = B = 1 << self.bits
        self.mask = B - 1

        @cache
        def kernel(p):
            if p == self.e:
                return 1
            if not self.connected(p):
                return 0
            a, b = self.sums(p)
            return b + ((a-b) << self.bits)
        self.kernel = kernel
        self.bern = cache(self._bern)
        self.sign = cache(self._sign)

    def cells(self, part):
        return sum(((1 << a)-1) << (i*self.s+i) for i,a in enumerate(part))

    def connected(self, p):
        # Rows are intervals. Every occupied row after the first must
        # share a column with its predecessor.
        below = ((p+self.pad) & self.guard) >> self.s
        links = p & (p >> self.s)
        return below == ((links+self.pad) & self.guard)

    def extrema(self, p):
        return (p & ~(self.e | (p << 1) | (p << self.s)),
                p & ~(self.e | (p >> 1) | (p >> self.s)))

    def terms(self, p, q):
        u = q
        while u:
            yield u, (1 if u.bit_count() & 1 else -1), self.kernel(p ^ u)
            u = (u-1) & q

    def sums(self, p):
        return tuple(sum(sgn*v for _,sgn,v in self.terms(p,q))
                     for q in self.extrema(p))

    def coefficients(self, v):
        out = []
        while v:
            a = v & self.mask
            if 2*a >= self.base:
                a -= self.base
            out.append(a)
            v = (v-a) >> self.bits
        return tuple(out)

    def _bern(self, v):
        a = self.coefficients(v)
        d = len(a)-1
        return tuple(sum(comb(d-i,j-i)*a[i] for i in range(j+1))
                     for j in range(d+1))

    def _sign(self, v):
        # Returns (used root isolation, rational witness of negativity).
        if all(a >= 0 for a in self.bern(v)):
            return False, None
        import sympy as sp
        x = sp.Symbol("x")
        f = sp.Poly.from_list(list(reversed(self.coefficients(v))), x, domain=sp.ZZ)
        g = f.sqf_part()
        for root in (0,1):
            if g.eval(root) == 0:
                g = g.exquo(sp.Poly(x-root, x))
        den = 16
        while True:
            iv = [tuple(ab) for ab,_ in
                  g.intervals(inf=0, sup=1, eps=sp.Rational(1,den))]
            gaps = list(zip([sp.S.Zero]+[b for a,b in iv],
                            [a for a,b in iv]+[sp.S.One]))
            if all(a < b for a,b in gaps):
                break
            den *= 4
        for a,b in gaps:
            t = (a+b)/2
            if f.eval(t) < 0:
                return True, Fraction(int(t.p),int(t.q))
        return True, None

    def coords(self, u):
        ans = []
        while u:
            b = u & -u
            i,j = divmod(b.bit_length()-1,self.s)
            ans.append((i+1,j+1))
            u ^= b
        return ans

    def close(self):
        self.kernel.cache_clear()
        self.bern.cache_clear()
        self.sign.cache_clear()

def seed(la,mu,degree,start,values):
    C = Corner(la[0], sum(la)-sum(mu))
    p = C.cells(la) ^ C.cells(mu)
    k = C.kernel(p)
    b = C.bern(k)
    expected = (0,)*start + tuple(values) + (0,)*(degree+1-start-len(values))
    print("seed",la,mu,"cells",p.bit_count(),"degree",len(b)-1,
          "nonzero",[(j,a) for j,a in enumerate(b) if a],
          "states",C.kernel.cache_info().currsize,flush=True)
    assert b == expected, (b,expected)
    C.close()

def shapes(w):
    # Every row is nonempty; mu_i <= lambda_{i+1} guarantees overlap.
    # Connected shapes with empty boundary rows reduce to these by translation.
    def inners(la,i,cap):
        yield ()
        if i == len(la):
            return
        high = min(cap, la[i]-1, la[i+1] if i+1<len(la) else la[i]-1)
        for t in range(1,high+1):
            for tail in inners(la,i+1,t-1):
                yield (t,)+tail
    for mask in range(1 << (w-1)):
        la = (w,)+tuple(i for i in range(w-1,0,-1) if mask & (1 << (i-1)))
        for mu in inners(la,0,w-1):
            yield la,mu

def sweep(w):
    C = Corner(w,w*(w+1)//2)
    diagrams = cache(C.cells)
    count = 0
    isolated = [0,0,0]
    negative = [0,0,0]
    zero = [0,0,0]
    first = [None,None,None]
    for la,mu in shapes(w):
        p = diagrams(la) ^ diagrams(mu)
        assert p & C.e and C.connected(p)
        count += 1
        if p == C.e:
            continue
        lo,hi = C.sums(p)
        k = C.kernel(p)
        assert k == hi + ((lo-hi) << C.bits)
        for j,v in enumerate((lo,hi,k)):
            zero[j] += v == 0
            root_test,t = C.sign(v)
            isolated[j] += root_test
            if t is not None:
                negative[j] += 1
                key = (p.bit_count(),la,mu)
                if first[j] is None or key < first[j][0]:
                    first[j] = (key,t,v,p)
    print("width",w,"connected cores",count,
          "(Dmin,Dmax,K) zeros",zero,"root tests",isolated,
          "negative",negative,flush=True)
    for j,item in enumerate(first):
        if item is None:
            continue
        key,t,v,p = item
        a = C.coefficients(v)
        print("smallest",("Dmin","Dmax","K")[j], key,
              "x",t,"value",sum(c*t**i for i,c in enumerate(a)),
              "monomial coefficients",a,"K Bernstein",C.bern(C.kernel(p)),flush=True)
        if j < 2:
            q = C.extrema(p)[j]
            print("deletions (cells,sign,child K at witness):",
                  [(C.coords(u),s,sum(c*t**i for i,c in enumerate(C.coefficients(h))))
                   for u,s,h in C.terms(p,q)],flush=True)
    C.close()
'''
(work / "corner.py").write_text(src)
exec(compile(src, str(work / "corner.py"), "exec"))
seed((9,8,7,6,5,3,1),(5,3,1),16,5,(1,9,36,192,16,2))
seed((16,15,14,8,6,5,3,1),(9,8,7),21,12,(50,12,2))
for width in range(1,8):
    sweep(width)
```
