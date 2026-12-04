```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm

# Independent check without algebraic-number or root-isolation software.
# First cover [0,1] with integer Bernstein tests. On failures, remove
# rational linear factors exactly and retry the residual polynomial.
def pm(s):
    return sum(1 << x for x in range(16) if (s & x).bit_count() % 2)

quart = pm(15)
cub = [pm(15 ^ (1 << i)) for i in range(4)]
bins = defaultdict(list)
for t in range(65536):
    c = t.bit_count()
    if c == 2*(t & quart).bit_count():
        bins[tuple(c-2*(t&m).bit_count() for m in cub)].append(t)
pool = {a | (b << 16) for ts in bins.values() for a in ts for b in ts}
labelled = len(pool)
swaps = [(1 << i, sum(1 << x for x in range(32) if (x >> i) & 3 == 1))
         for i in range(4)]
def maxsets(ss):
    ss = set(ss) - {0}
    return tuple(sorted(s for s in ss if not any(s != t and s & t == s for t in ss)))

def profile(t):
    c = [(t >> s) & 1 for s in range(32)]
    w = c.copy()
    for i in range(5):
        h = 1 << i
        for s in range(32):
            if s & h:
                c[s] -= c[s ^ h]
                x,y = w[s ^ h],w[s]
                w[s ^ h],w[s] = x+y,x-y
    H = maxsets(s for s in range(32) if c[s])
    assert H == maxsets(s for s in range(32) if w[s])
    assert all(s.bit_count() <= 3 for s in H)
    a = [0,-1,0,0]
    g = [[0]*3 for _ in range(5)]
    for s,coef in enumerate(c):
        if not coef: continue
        j = s.bit_count()
        a[j] += coef
        for i in range(5):
            if s >> i & 1: g[i][j-1] += coef
    while a and not a[-1]: a.pop()
    while a and not a[0]: a = a[1:]
    while a and not sum(a):
        b = a[:-1]
        for j in range(1,len(b)): b[j] += b[j-1]
        a = b
    return H,a,tuple(map(tuple,g))

@lru_cache(None)
def templates(H):
    T = set()
    for r in range(1,len(H)+1):
        for hs in combinations(H,r):
            m = [sum((s>>i)&1 for s in hs) for i in range(5)]
            den = lcm(*(x for x in m if x))
            T.add((sum(1<<i for i in range(5) if m[i]),
                   tuple(r*den//x if x else 0 for x in m),den))
    return sorted(T,key=lambda x:(-x[0].bit_count(),x[2]))

def easy(v,D,H):
    if sum(map(abs,v)) <= D: return "box"
    if sum(z*z for z in v) > D*D: return None
    active = sum(1<<i for i in range(5) if v[i])
    return next(("uniform" for s,w,d in templates(H)
                 if active & ~s == 0 and
                 sum(x*y*y for x,y in zip(w,v)) <= d*D*D), None)

def visit(H,a,g,k=0,n=1):
    A,B,C,E = (a+[0]*4)[:4]
    def F(j): return ((E*j+C*n)*j+B*n*n)*j+A*n**3
    def dF(j): return (3*E*j+2*C*n)*j+B*n*n
    l,r = 3*F(k),3*F(k+1)
    ff = l,l+dF(k),r-dF(k+1),r
    if min(ff)>0 or max(ff)<0: return True
    if all(easy(tuple(2*u*n*n+b*n*(i+j)+2*c*i*j for u,b,c in g),2*n*n,H)
           for i,j in [(k,k),(k,k+1),(k+1,k+1)]): return True
    return n < 128 and visit(H,a,g,2*k,2*n) and visit(H,a,g,2*k+1,2*n)

def divide(a,r):
    b = [Q(0)]*(len(a)-1)
    b[-1] = a[-1]
    for j in reversed(range(1,len(b))): b[j-1] = a[j]+r*b[j]
    assert a[0] == -r*b[0]
    D = lcm(*(Q(x).denominator for x in b))
    return [int(D*x) for x in b]

def mixtures(k,d):
    if k==1: yield (d,); return
    for i in range(d+1):
        for ns in mixtures(k-1,d-i): yield (i,)+ns

stats,isolated = Counter(),Counter()
special = []
orbits = 0
while pool:
    t = pool.pop()
    todo = [t]
    while todo:
        a = todo.pop()
        for d,m in swaps:
            v = (a ^ (a >> d)) & m
            b = a ^ v ^ (v << d)
            if b in pool: pool.remove(b); todo.append(b)
    orbits += 1
    H,a,g = profile(t)
    active = sum(1<<i for i in range(5) if any(g[i]))
    diag = "nonidentity" if a else "identity"
    if not active or any(active & ~s == 0 for s in H):
        stats[diag,"Bessel"] += 1
        continue
    if visit(H,a,g):
        stats[diag,"Bernstein"] += 1
        continue
    assert a
    # Rational-root theorem. The unreduced numerator divides the constant
    # and the reduced denominator divides the leading coefficient.
    candidates = {Q(i,j) for i in range(1,abs(a[0])+1) if a[0]%i == 0
                  for j in range(i+1,abs(a[-1])+1) if a[-1]%j == 0}
    for r in sorted(candidates):
        if sum(z*r**j for j,z in enumerate(a)): continue
        v = tuple(x+y*r+z*r*r for x,y,z in g)
        D = lcm(*(z.denominator for z in v))
        vi = tuple(int(z*D) for z in v)
        active = sum(1<<i for i in range(5) if v[i])
        K = maxsets(s & active for s in H)
        kind = easy(vi,D,K)
        if not kind:
            for d in range(2,5):
                for ns in mixtures(len(K),d):
                    marg = [sum(n for n,s in zip(ns,K) if s>>i&1) for i in range(5)]
                    if any(z and not m for z,m in zip(v,marg)): continue
                    bound = sum(d*z*z/m for z,m in zip(v,marg) if z)
                    if bound <= 1:
                        special.append((hex(t),str(r),H,K,tuple(map(str,v)),ns,str(bound)))
                        kind = "nonuniform"
                        break
                if kind: break
        assert kind, (hex(t),r,H,v)
        isolated[str(r),kind] += 1
        while len(a)>1 and not sum(z*r**j for j,z in enumerate(a)): a = divide(a,r)
    assert visit(H,a,g), (hex(t),H,a,g)
    stats[diag,"factored"] += 1
print("labelled / orbits",labelled,orbits)
print("complete cover",sorted(stats.items()))
print("exact rational point cases after factoring", sorted(isolated.items()))
print("nonuniform certificates: gate, p, maximal supports, active-reduced supports, derivatives, multiplicities, squared bound")
for row in special: print(row)
```
