```python
from itertools import product
from functools import cache
from collections import defaultdict, Counter
from math import comb, prod
from fractions import Fraction
from time import monotonic
import numpy as np

def subsets(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1) & s

@cache
def gb(q,n,j):
    if j<0 or j>n:
        return 0
    if j==0 or j==n:
        return 1
    return gb(q,n-1,j-1) + q**j*gb(q,n-1,j)

@cache
def w(n):
    return tuple((-1)**(n+i)*comb(n-i,i) for i in range(n//2+1))

def conv(a,b):
    v = [0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        if c:
            for j,z in enumerate(b):
                v[i+j] += c*z
    return tuple(v)

def axpy(dst,n,src):
    for i,v in enumerate(src):
        dst[i] += n*v

@cache
def maps(q,k,p):
    return sum(c*q**(k*i) for i,c in enumerate(p) if c)

class Family:
    def __init__(self,q,m):
        self.q,self.h = q,m+1
        pts = list(product(range(q),repeat=m))
        N = len(pts)
        full = (1<<N)-1
        def rank(s):
            piv = {}
            for i,p in enumerate(pts):
                if not s>>i&1:
                    continue
                v = [1,*p]
                for j in range(m+1):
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
        self.cl = [sum(1<<i for i in range(N) if self.rk[s|1<<i]==self.rk[s])
                   for s in range(full+1)]
        self.spaces = sorted(set(self.cl))
        gen = []
        def generator(f):
            perm = [pts.index(f(p)) for p in pts]
            tab = [0]*(full+1)
            for s in range(1,full+1):
                b = s&-s
                tab[s] = tab[s^b] | 1<<perm[b.bit_length()-1]
            gen.append(tab)
        for i in range(m):
            generator(lambda p:tuple((v+(j==i))%q for j,v in enumerate(p)))
            for l in range(m):
                if i!=l:
                    generator(lambda p:tuple((v+(p[l] if j==i else 0))%q
                                             for j,v in enumerate(p)))
        generator(lambda p:(p[1],p[0],*p[2:]))
        self.rep = {}
        self.states = []
        for a in range(full+1):
            for b in subsets(full^a):
                s = a,b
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
                            self.rep[t] = s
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
        rows = []
        q = self.q
        for (u,v),p in hist.items():
            # Exact-survivor graph maps onto a specified j-dimensional space.
            sur = tuple(sum(p[a]*prod(q**a-q**i for i in range(j))
                            for a in range(j,u+1)) for j in range(u+1))
            assert min(sur)>=0
            rows.append((u,v,tuple(p[:u+1]),tuple((j,c) for j,c in enumerate(sur) if c)))
        return rows

    @cache
    def J(self,s,k):
        n = self.rk[s[0]|s[1]]+k
        if not n:
            return (1,)
        agg = [[0]*(f//2+1) for f in range(n)]
        for u,v,p,_ in self.rows(s):
            for e in range(min(k if v[0] else 0,n-1-u)+1):
                c = gb(self.q,k,e)*maps(self.q,k-e,p)
                if c:
                    axpy(agg[u+e],c,self.J(v,e))
        out = [0]*(n//2+1)
        for f,g in enumerate(agg):
            axpy(out,-1,conv(g,w(n-f)))
        return tuple(out)

    @cache
    def term(self,v,e,gap):
        return conv(self.J(v,e),w(gap))

    def newton(self,s,r):
        # G(k,t) = sum_m [k choose m]_q C_m(t).
        # m counts the dimension of D together with the image of the graph map.
        q = self.q
        C = [[0]*((r-1)//2+1) for _ in range(r)]
        for u,v,_,sur in self.rows(s):
            for e in range((r-1-u if v[0] else min(0,r-1-u))+1):
                g = self.term(v,e,r-1-e-u)
                for j,c in sur:
                    axpy(C[e+j],gb(q,e+j,e)*c,g)
        return C

def advance(C,q):
    # [N+1 choose i] = q^i [N choose i] + [N choose i-1].
    return [[q**i*a+b for a,b in zip(row,nxt)]
            for i,(row,nxt) in enumerate(zip(C,C[1:]+[[0]*len(C[0])]))]

grid = sorted({Fraction(16+i,16)*Fraction(2)**e for e in range(-65,67) for i in range(16)})
pairs = [(z.numerator,z.denominator) for z in grid]
z = np.array([float(v) for v in grid])

@cache
def powers(d):
    vals = np.empty((d+1,len(z)))
    left = z<=1
    for i in range(d+1):
        vals[i,left] = (-z[left])**i
        vals[i,~left] = (-1)**i*(1/z[~left])**(d-i)
    return vals

def exactsign(row,j):
    a,b = pairs[j]
    v = row[-1]
    bp = 1
    for c in reversed(row[:-1]):
        bp *= b
        v = -a*v + bp*c
    return (v>0)-(v<0)

def certify(C):
    rows = [g for g in C if any(g)]
    if not rows or rows[0] is not C[0]:
        return False
    d = len(C[0])-1
    if min(C[0][0],C[0][-1])<=0 or any(min(g[0],g[-1])<0 for g in rows):
        return False
    # Floating point only proposes grid indices. Every accepted sign is exact.
    norms = [max(map(abs,g)) for g in rows]
    mat = np.array([[c/n for c in g] for n,g in zip(norms,rows)])
    approx = np.einsum('ij,jk->ik',mat,powers(d),optimize=False)
    base = approx[0]
    nonzero = np.flatnonzero(base)
    sg = np.signbit(base[nonzero])
    changes = np.flatnonzero(sg[1:]!=sg[:-1])+1
    if len(changes)!=d:
        return False
    groups = np.split(nonzero,changes)
    for i in range(1,d):
        sign = (-1)**i
        ix = groups[i]
        js = ix[np.all(sign*approx[:,ix]>=0,axis=0)]
        if not len(js):
            return False
        for j in dict.fromkeys((js[len(js)//2],js[len(js)//4],js[3*len(js)//4],js[0],js[-1])):
            if exactsign(rows[0],j)==sign and all(sign*exactsign(g,j)>=0 for g in rows[1:]):
                break
        else:
            return False
    return True

def sturm(g):
    import sympy as S
    t = S.Symbol('t')
    p = S.Poly.from_list(list(reversed(g)),t).sqf_part()
    assert p.eval(0)>0 or p.eval(0)<0
    return int(p.degree()),int(p.count_roots(-S.oo,0))

def sweep(q,m,ranks,seconds):
    start = monotonic()
    F = Family(q,m)
    print("q,h,orbits",q,m+1,len(F.states),flush=True)
    for r in ranks:
        hist = Counter()
        singles = exact_sturms = 0
        misses = []
        worst = None
        for idx,s in enumerate(F.states):
            C = F.newton(s,r)
            for _ in range(r-F.h):
                C = advance(C,q)
            for offset in range(2*r+1):
                if certify(C):
                    hist[offset] += 1
                    if worst is None or offset>worst[0]:
                        worst = offset,s
                    break
                singles += 1
                if not certify([C[0]]):
                    exact_sturms += 1
                    d,n = sturm(C[0])
                    if d!=n:
                        print("CANDIDATE q,m,r,(A,B),k,gamma,sqfree-degree,negative-count",
                              q,m,r,s,r-F.h+offset,C[0],d,n,flush=True)
                        raise SystemExit
                C = advance(C,q)
            else:
                misses.append(s)
            if monotonic()-start>seconds:
                print("time limit; partial rank",r,"completed",idx+1,
                      "all-k",sum(hist.values()),"misses",misses,flush=True)
                return
        print("r",r,"all-k",sum(hist.values()),"pointwise checks",singles,
              "Sturm fallbacks",exact_sturms,"tail shifts",dict(sorted(hist.items())),
              "worst",worst,"misses",misses,flush=True)
        F.term.cache_clear()

sweep(2,3,range(16,41),115)
sweep(3,2,range(21,41),155)
```
