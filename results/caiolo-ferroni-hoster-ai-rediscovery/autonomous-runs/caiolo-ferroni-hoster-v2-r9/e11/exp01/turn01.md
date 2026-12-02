```python
from itertools import product
from functools import cache
from collections import defaultdict, Counter
from math import comb, prod, lcm, gcd
from fractions import Fraction

def trim(a):
    a = list(a)
    while len(a) > 1 and not a[-1]:
        a.pop()
    return tuple(a) or (0,)

def add(a, b):
    c = [0] * max(len(a), len(b))
    for i, v in enumerate(a):
        c[i] += v
    for i, v in enumerate(b):
        c[i] += v
    return trim(c)

def sc(a, n):
    return trim(n*v for v in a)

def mul(a, b):
    c = [0] * (len(a)+len(b)-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] += u*v
    return trim(c)

def ev(a, z):
    v = 0
    for c in reversed(a):
        v = v*z+c
    return v

def shift(a, z):
    return trim(sum(a[j]*comb(j,i)*z**(j-i) for j in range(i,len(a)))
                for i in range(len(a)))

def subs(s):
    t = s
    while True:
        yield t
        if not t:
            break
        t = (t-1) & s

@cache
def w(n):
    return tuple((-1)**(n+i)*comb(n-i,i) for i in range(n//2+1))

@cache
def gauss(q, n, e):
    return prod(q**n-q**i for i in range(e)) // prod(q**e-q**i for i in range(e))

class Family:
    def __init__(self, q, m):
        self.q, self.m = q, m
        self.pts = list(product(range(q), repeat=m))
        self.N = len(self.pts)
        self.all = (1 << self.N)-1
        bits = [1 << i for i in range(self.N)]
        def rank(s):
            piv = {}
            for i, p in enumerate(self.pts):
                if not s & bits[i]:
                    continue
                v = [1,*p]
                for j in range(m+1):
                    if not v[j]:
                        continue
                    if j not in piv:
                        z = pow(v[j],-1,q)
                        piv[j] = [(x*z)%q for x in v]
                        break
                    z = v[j]
                    v = [(x-z*y)%q for x,y in zip(v,piv[j])]
            return len(piv)
        self.rk = [rank(s) for s in range(self.all+1)]
        self.cl = [sum(b for b in bits if self.rk[s|b] == self.rk[s])
                   for s in range(self.all+1)]
        self.spaces = sorted(set(self.cl))
        gen = []
        def generator(f):
            perm = [self.pts.index(f(p)) for p in self.pts]
            table = [0]*(self.all+1)
            for s in range(1,self.all+1):
                b = s & -s
                table[s] = table[s^b] | (1 << perm[b.bit_length()-1])
            gen.append(table)
        for i in range(m):
            generator(lambda p: tuple((v+(j==i))%q for j,v in enumerate(p)))
            for l in range(m):
                if l != i:
                    generator(lambda p: tuple((v+(p[l] if j==i else 0))%q
                                              for j,v in enumerate(p)))
        generator(lambda p: (p[1],p[0],*p[2:]))
        self.rep = {}
        self.reps = []
        for a in range(self.all+1):
            for b in subs(self.all^a):
                s = (a,b)
                if s in self.rep:
                    continue
                self.reps.append(s)
                self.rep[s] = s
                todo = [s]
                while todo:
                    c,d = todo.pop()
                    for g in gen:
                        t = g[c],g[d]
                        if t not in self.rep:
                            self.rep[t] = s
                            todo.append(t)
        assert len(self.rep) == 3**self.N
        self.spanning = [s for s in self.reps if s[0] and self.rk[s[0]|s[1]]==m+1]

    @cache
    def rows(self, s):
        # If exactly C of the available pins survive, translate by a linear
        # section vanishing on span(C). The lower matroid is again in the family.
        a,b = s
        hist = defaultdict(lambda: [0]*(self.m+2))
        for U in self.spaces:
            u = self.rk[U]
            aa, bb = a&U, b&U
            for c in subs(bb):
                if self.rk[aa|c]!=u or self.cl[c]&bb != c:
                    continue
                row = hist[self.rep[aa,c],u]
                # Inclusion-exclusion counts maps U -> F_q^(k-e) by their
                # exact zero set on bb, summing over all possible graph kernels.
                for t in subs(bb^c):
                    row[u-self.rk[c|t]] += (-1)**t.bit_count()
        return [(v,u,trim(p)) for (v,u),p in hist.items()]

    @cache
    def flats(self, s, k):
        q = self.q
        out = []
        for v,u,p in self.rows(s):
            for e in range((k if v[0] else 0)+1):
                count = gauss(q,k,e)*ev(p,q**(k-e))
                assert count >= 0
                if count:
                    out.append((u+e,v,e,count))
        top = self.rk[s[0]|s[1]]+k
        assert [(v,e,n) for f,v,e,n in out if f==top] == [(s,k,1)]
        return out

    @cache
    def J(self, s, k):
        n = self.rk[s[0]|s[1]]+k
        if not n:
            return (1,)
        p = (0,)
        for f,v,e,count in self.flats(s,k):
            if f<n:
                p = add(p,sc(mul(self.J(v,e),w(n-f)),-count))
        return p

    @cache
    def G(self, s, k, r):
        p = (0,)
        for f,v,e,count in self.flats(s,k):
            if f<r:
                p = add(p,sc(mul(self.J(v,e),w(r-1-f)),count))
        return p

@cache
def lagrange(q,r):
    nodes = [q**j for j in range(r)]
    den = [prod(z-y for y in nodes if y!=z) for z in nodes]
    D = lcm(*map(abs,den))
    basis = []
    for z,b in zip(nodes,den):
        p = (D//b,)
        for y in nodes:
            if y!=z:
                p = mul(p,(-y,1))
        basis.append(p)
    return D,basis

def interpolate(F,s,r):
    # Each type contributes [k choose e]_q times a polynomial of degree
    # at most u in Q/q^e. Its degree in Q=q^k is <= e+u < r.
    # For 0<=k<e the Gaussian polynomial vanishes at Q=q^k.
    D,L = lagrange(F.q,r)
    d = (r-1)//2
    P = [(0,)]*(d+1)
    for k,l in enumerate(L):
        g = F.G(s,k,r)
        for i,c in enumerate(g):
            P[i] = add(P[i],sc(l,c))
    assert tuple(ev(p,F.q**r) for p in P) == tuple(D*c for c in F.G(s,r,r))
    return P,D

def disc(P):
    a,b,c = P[:3]
    if len(P)==3:
        return add(mul(b,b),sc(mul(a,c),-4))
    d = P[3]
    bc,ad = mul(b,c),mul(a,d)
    return add(add(mul(bc,bc),sc(mul(ad,bc),18)),
               add(sc(mul(ad,ad),-27),
                   sc(add(mul(a,mul(c,mul(c,c))),mul(d,mul(b,mul(b,b)))),-4)))

def strict_tail(p,z):
    v = shift(p,z)
    return v[0]>0 and min(v)>=0

def sq_sturm(g):
    import sympy as S
    x = S.Symbol('t')
    p = S.Poly.from_list(list(reversed(g)),x).sqf_part()
    assert p.eval(0)!=0
    return int(p.degree()),int(p.count_roots(-S.oo,0))

families = [Family(2,3),Family(3,2)]
saved = {}
for F in families:
    q,h = F.q,F.m+1
    print("base q,h; all orbits, eligible orbits, eligible labeled colorings:",
          q,h,len(F.reps),len(F.spanning),
          sum(bool(a) and F.rk[a|b]==h for a,b in F.rep),flush=True)
    for r in (5,7,6,8):
        k0 = max(0,r-h)
        tails = Counter()
        exceptions = []
        ratio = None
        rows5 = []
        for s in F.spanning:
            P,D = interpolate(F,s,r)
            discriminant = disc(P)
            saved[q,r,s] = P,D
            for k in range(k0,k0+17):
                z = q**k
                if all(strict_tail(p,z) for p in [*P,discriminant]):
                    tails[k] += 1
                    break
                g = trim(ev(p,z)//D for p in P)
                if min(g)<=0 or ev(discriminant,z)<=0:
                    degree,negative = sq_sturm(g)
                    exceptions.append((s,k,g,degree,negative))
                    if degree!=negative:
                        print("CANDIDATE",q,h,r,s,k,g,degree,negative,flush=True)
            else:
                print("NO TAIL CERTIFICATE",q,r,s,flush=True)
            if r==5:
                a,b,c = P
                rows5.append((s,a,b,c))
                for k in [*range(k0,k0+8),None]:
                    if k is None:
                        if 2*(len(b)-1) != len(a)+len(c)-2:
                            continue
                        R = Fraction(b[-1]**2,4*a[-1]*c[-1])
                    else:
                        z = q**k
                        R = Fraction(ev(b,z)**2,4*ev(a,z)*ev(c,z))
                    if ratio is None or R<ratio[0]:
                        ratio = R,s,k
        print("rank",r,"first physical k",k0,"tail certificate start k histogram",
              dict(sorted(tails.items())),"exceptional finite samples",exceptions[:3],
              "total exceptions",len(exceptions),flush=True)
        if r==5:
            R,s,k = ratio
            certified = 0
            for state,a,b,c in rows5:
                p = add(sc(mul(b,b),R.denominator),sc(mul(a,c),-4*R.numerator))
                for j in range(k0,k0+17):
                    if min(shift(p,q**j))>=0:
                        certified += 1
                        break
                    if ev(p,q**j)<0:
                        break
            print("rank 5 lower bound B^2/(4AC)",str(R),"witness (A,B) masks,k",
                  s,k,"certified orbits",certified,"of",len(rows5),flush=True)

F = families[1]
def mask(points):
    return sum(1<<F.pts.index(p) for p in points)
a = mask([(0,0),(1,0),(0,1)])
for point in [(2,0),(1,1)]:
    s = F.rep[a,mask([point])]
    for k,r in [(2,5),(4,7),(4,5)]:
        g = F.G(s,k,r)
        print("ternary pinned point",point,"k,r",k,r,"gamma",g,
              "sqfree degree, negative roots",sq_sturm(g))
```
