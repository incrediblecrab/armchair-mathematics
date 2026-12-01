```python
from functools import lru_cache, cache
from fractions import Fraction
from itertools import product
from math import comb, gcd
from time import monotonic

# Test the nested-cap family for all three block sizes, allowing the
# three uniform ranks, the inner cap, and the outer cap to vary.
# A marked leaf (d,h) extracts [binom(a-d,h)] from a U_{d,a} flag count.
# On first leaving the full leaf for rank j<d, Vandermonde gives
# binom(d,j-h); before that drop the mark stays with the full leaf.
def free(p): return (0,p)
def marked(d,h): return (1,d,h) if h else free(d)
def numeric(d,a): return (4,d,a)
def cap(s,T): return (3,s,T) if s < rank(T) else T

@lru_cache(32768)
def rank(T):
    if T[0] == 2: return sum(map(rank,T[1]))
    return T[1]

def pack(kids):
    p = sum(t[1] for t in kids if t[0]==0)
    L = sorted(t for t in kids if t[0]!=0)
    if p: L.insert(0, free(p))
    if not L: return free(0)
    return L[0] if len(L)==1 else (2,tuple(L))

@lru_cache(32768)
def join(X,Y):
    return pack((X[1] if X[0]==2 else (X,)) + (Y[1] if Y[0]==2 else (Y,)))

@lru_cache(49152)
def below(T,j):
    d = rank(T)
    if j==d: return ((T,1),)
    assert 0<=j<d
    kind = T[0]
    if kind==0: return ((free(j),comb(d,j)),)
    if kind==1:
        h = T[2]
        return ((free(j),comb(d,j-h)),) if j>=h else ()
    if kind==4: return ((free(j),comb(T[2],j)),)
    if kind==3: return below(T[2],j)
    L = T[1]
    X,Y = L[0],pack(L[1:])
    out = {}
    for i in range(max(0,j-rank(Y)),min(j,rank(X))+1):
        for A,u in below(X,i):
            for B,v in below(Y,j-i):
                C = join(A,B)
                out[C] = out.get(C,0)+u*v
    return tuple(out.items())

@cache
def weight(gap,dual):
    n = gap-dual
    return tuple((-1)**(i+gap+1)*comb(n-i,i) for i in range(n//2+1))

@lru_cache(32768)
def assemble(T,r,dual):
    if not r: return (1,)
    out = [0]*((r-dual)//2+1)
    for j in range(r):
        row = [0]*(j//2+1)
        for A,v in below(T,j):
            for i,c in enumerate(assemble(A,j,0)):
                row[i] += v*c
        for i,c in enumerate(row):
            for k,b in enumerate(weight(r-j,dual)):
                out[i+k] += c*b
    return tuple(out)

def nested(r,s,X,Y,Z):
    return assemble(join(cap(s,join(X,Y)),Z),r,1)

assert nested(7,4,free(2),free(3),free(4)) == (22,1926,10128,3305)
g0 = nested(7,4,numeric(2,7),numeric(3,13),numeric(4,25))
g1 = [0]*4
for i,j,k in product(range(2),range(3),range(4)):
    g = nested(7,4,marked(2,i),marked(3,j),marked(4,k))
    for l,a in enumerate(g):
        g1[l] += comb(5,i)*comb(10,j)*comb(21,k)*a
assert tuple(g1)==g0
print("independent numeric/Newton cross-check (a,b,c)=(7,13,25):",g0,flush=True)

def experiment(r,deadline):
    grid = [Fraction(h,16)*Fraction(2)**e for e in range(-2*r,6) for h in range(16,32)]
    allbits = (1<<len(grid))-1
    @cache
    def signs(g):
        pos = neg = 0
        for j,q in enumerate(grid):
            a,p = g[-1],1
            for b in g[-2::-1]:
                p *= q.denominator
                a = -a*q.numerator+b*p
            if a>0: pos |= 1<<j
            if a<0: neg |= 1<<j
        return pos,neg
    def separators(pos,neg):
        ans = []
        for i in range(1,(r-1)//2):
            mask = (neg if i%2 else pos) >> (ans[-1]+1 if ans else 0)
            if not mask: break
            ans.append((mask & -mask).bit_length()-1 + (ans[-1]+1 if ans else 0))
        return [str(grid[i]) for i in ans]
    shapes = rows = certified = 0
    globpos = globneg = allbits
    globend = True
    complete = True
    failed = []
    # If d or e exceeds s it can be lowered to s without changing the
    # truncated inner matroid. Likewise one may replace f>r with r.
    # An inner cap >=r or >=d+e reduces to the single-cap experiment.
    shapespec = ((s,d,e,f) for s in range(1,r) for d in range(1,s+1)
                 for e in range(d,s+1) if d+e>s
                 for f in range(r-s,r+1))
    for s,d,e,f in shapespec:
        if monotonic()>deadline:
            complete = False
            break
        pos = neg = allbits
        endpoints = True
        for i,j,k in product(range(d),range(e),range(f)):
            g = nested(r,s,marked(d,i),marked(e,j),marked(f,k))
            rows += 1
            div = gcd(*g)
            if not div: continue
            p,n = signs(tuple(a//div for a in g))
            if i==j==k==0:
                pos &= p
                neg &= n
                endpoints &= g[0]>0 and g[-1]>0
            else:
                pos &= allbits ^ n
                neg &= allbits ^ p
                endpoints &= g[0]>=0 and g[-1]>=0
        globpos &= pos
        globneg &= neg
        globend &= endpoints
        shapes += 1
        if endpoints and len(separators(pos,neg))==(r-1)//2-1:
            certified += 1
        else:
            failed.append((s,d,e,f))
    print("outer rank",r,"all shapes finished",complete,"shapes",shapes,
          "Newton rows",rows,"individually certified shapes",certified,
          "common endpoints",globend,"common separators at minus",separators(globpos,globneg),
          "first unresolved shapes",failed[:3],flush=True)
    if failed and monotonic()<deadline:
        from sympy import Poly, Symbol
        z = Symbol("z")
        for s,d,e,f in failed[:6]:
            for u,v,w in product((0,3,10**4),repeat=3):
                g = nested(r,s,numeric(d,d+u),numeric(e,e+v),numeric(f,f+w))
                pol = Poly.from_list(g[::-1],z)
                nr = sum(m for _,m in pol.intervals(sup=0))
                if nr!=len(g)-1:
                    print("COUNTEREXAMPLE caps outer,inner",r,s,"uniform (rank,size)",
                          (d,d+u),(e,e+v),(f,f+w),"gamma",g,
                          "nonpositive real gamma roots with multiplicity",nr,flush=True)
                    raise SystemExit
    return complete

deadline = monotonic()+220
for r in range(5,11):
    if not experiment(r,deadline): break
    for fn in (rank,join,below,assemble): fn.cache_clear()
```
