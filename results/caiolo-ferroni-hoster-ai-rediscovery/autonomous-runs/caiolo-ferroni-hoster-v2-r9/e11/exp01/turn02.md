```python
from itertools import product
from functools import cache
from collections import defaultdict, Counter
from math import comb, prod, gcd
from fractions import Fraction
from time import monotonic

def subsets(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1) & s

def conv(a,b):
    v = [0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        if c:
            for j,z in enumerate(b):
                v[i+j] += c*z
    return tuple(v)

def axpy(dst,n,src):
    for i,z in enumerate(src):
        dst[i] += n*z

@cache
def w(n):
    return tuple((-1)**(n+i)*comb(n-i,i) for i in range(n//2+1))

@cache
def gb(q,k,e):
    return prod(q**k-q**i for i in range(e))//prod(q**e-q**i for i in range(e))

def value(p,z):
    a = 0
    for v in reversed(p):
        a = a*z+v
    return a

class Search:
    def __init__(self,q,m):
        self.q,self.h = q,m+1
        pts = list(product(range(q),repeat=m))
        N = len(pts)
        full = (1<<N)-1
        def rank(s):
            piv = {}
            for i,p in enumerate(pts):
                if not (s>>i)&1:
                    continue
                v = [1,*p]
                for j,a in enumerate(v):
                    a = v[j]
                    if not a:
                        continue
                    if j not in piv:
                        z = pow(a,-1,q)
                        piv[j] = tuple(x*z%q for x in v)
                        break
                    v = [(x-a*y)%q for x,y in zip(v,piv[j])]
            return len(piv)
        self.rk = [rank(s) for s in range(full+1)]
        self.cl = [sum(1<<i for i in range(N) if self.rk[s|1<<i]==self.rk[s]) for s in range(full+1)]
        self.spaces = sorted(set(self.cl))
        gen = []
        def add(f):
            perm = [pts.index(f(p)) for p in pts]
            tab = [0]*(full+1)
            for s in range(1,full+1):
                b = s&-s
                tab[s] = tab[s^b] | 1<<perm[b.bit_length()-1]
            gen.append(tab)
        for i in range(m):
            add(lambda p:tuple((v+(j==i))%q for j,v in enumerate(p)))
            for l in range(m):
                if i!=l:
                    add(lambda p:tuple((v+(p[l] if j==i else 0))%q for j,v in enumerate(p)))
        add(lambda p:(p[1],p[0],*p[2:]))
        self.rep = {}
        self.states = []
        for a in range(full+1):
            for b in subsets(full^a):
                s = (a,b)
                if s in self.rep:
                    continue
                if a and self.rk[a|b]==m+1:
                    self.states.append(s)
                self.rep[s] = s
                todo = [s]
                while todo:
                    c,d = todo.pop()
                    for g in gen:
                        t = g[c],g[d]
                        if t not in self.rep:
                            self.rep[t]=s
                            todo.append(t)
        assert len(self.rep)==3**N

    @cache
    def rows(self,s):
        a,b = s
        hist = defaultdict(lambda:[0]*(self.h+1))
        for U in self.spaces:
            u = self.rk[U]
            aa,bb = a&U,b&U
            for c in subsets(bb):
                if self.rk[aa|c]!=u or self.cl[c]&bb!=c:
                    continue
                row = hist[u,self.rep[aa,c]]
                for t in subsets(bb^c):
                    row[u-self.rk[c|t]] += (-1)**t.bit_count()
        return [(u,v,tuple(p)) for (u,v),p in hist.items()]

    @cache
    def J(self,s,k):
        n = self.rk[s[0]|s[1]]+k
        if n==0:
            return (1,)
        agg = [[0]*(f//2+1) for f in range(n)]
        for u,v,p in self.rows(s):
            for e in range(min(k if v[0] else 0,n-1-u)+1):
                c = gb(self.q,k,e)*value(p,self.q**(k-e))
                assert c>=0
                if c:
                    axpy(agg[u+e],c,self.J(v,e))
        out = [0]*(n//2+1)
        for f,poly in enumerate(agg):
            axpy(out,-1,conv(poly,w(n-f)))
        return tuple(out)

    @cache
    def factor(self,v,e,gap):
        return conv(self.J(v,e),w(gap))

    def matrix(self,s,r,origin):
        # Rows are coefficients of y^j in D*G(t,Q), Q=q^origin+y, D>0.
        q = self.q
        d = (r-1)//2
        factors = defaultdict(lambda:[0]*(d+1))
        for u,v,p in self.rows(s):
            for e in range((r-1-u if v[0] else min(0,r-1-u))+1):
                g = self.factor(v,e,r-1-u-e)
                for a,c in enumerate(p):
                    if c:
                        axpy(factors[e,a],c,g)
        out = [[0]*(d+1) for _ in range(r)]
        for (e,a),g in factors.items():
            basis = shifted_basis(q,r,e,a,origin)
            for j,c in enumerate(basis):
                if c:
                    axpy(out[j],c,g)
        return tuple(tuple(z//(gcd(*row) or 1) for z in row) for row in out)

@cache
def shifted_basis(q,r,e,a,k0):
    # D clears denominators of [k choose e]_q (Q/q^e)^a for e+a<r.
    D = q**comb(r,2)*prod(q**j-1 for j in range(1,r))
    den = q**(e*a)*prod(q**e-q**i for i in range(e))
    assert D%den==0
    z = q**k0
    p = (D//den,)
    for i in range(e):
        p = conv(p,(z-q**i,1))
    for _ in range(a):
        p = conv(p,(z,1))
    return p

grid = sorted({Fraction(16+i,16)*Fraction(2)**b
               for b in range(-19,22) for i in range(16)})
pairs = [(v.numerator,v.denominator) for v in grid]

def evalneg(row,j):
    a,b = pairs[j]
    v = row[-1]
    bp = 1
    for c in reversed(row[:-1]):
        bp *= b
        v = -a*v + bp*c
    return v

def separators(mats):
    d = len(mats[0][0])-1
    if any(m[0][0]<=0 or m[0][-1]<=0 for m in mats):
        return None
    rows = list(dict.fromkeys(row for m in mats for row in m if any(row)))
    if any(row[0]<0 or row[-1]<0 for row in rows):
        return None
    base = mats[0][0]
    groups = [[]]
    sign = 1
    for j in range(len(grid)):
        v = evalneg(base,j)
        if not v:
            continue
        if v*sign<0:
            groups.append([])
            sign = -sign
        groups[-1].append(j)
    if len(groups)!=d+1:
        return None
    sep = []
    for i in range(1,d):
        js = groups[i]
        mid = (js[0]+js[-1])//2
        sign = (-1)**i
        for j in sorted(js,key=lambda j:abs(j-mid)):
            if all(evalneg(row,j)*sign>0 for row in rows):
                sep.append(grid[j])
                break
        else:
            return None
    return tuple(sep)

start = monotonic()
for F in (Search(2,3),Search(3,2)):
    q,h = F.q,F.h
    print("base",q,h,"eligible orbits",len(F.states),flush=True)
    for r in range(5,21):
        k0 = r-h
        mats = [F.matrix(s,r,k0) for s in F.states]
        seps = separators(mats)
        if seps is not None:
            print("r",r,"all k >=",k0,"common separator magnitudes",
                  ",".join(map(str,seps)),flush=True)
        else:
            counts = Counter()
            misses = []
            for s,m in zip(F.states,mats):
                if separators([m]) is not None:
                    counts["at origin"] += 1
                    continue
                for off in (1,2,3,4):
                    m1 = F.matrix(s,r,k0+off)
                    if separators([m1]) is None:
                        continue
                    if all(separators([[F.matrix(s,r,k0+j)[0]]]) is not None for j in range(off)):
                        counts["shift "+str(off)] += 1
                        break
                else:
                    misses.append(s)
            print("r",r,"orbitwise all-k certificates",dict(counts),
                  "uncertified",len(misses),misses[:4],flush=True)
        if monotonic()-start>235:
            print("time budget at",q,r,flush=True)
            break
    if monotonic()-start>235:
        break
print("elapsed seconds",int(monotonic()-start))
```
