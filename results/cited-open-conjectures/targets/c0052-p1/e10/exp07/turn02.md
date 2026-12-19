```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb
import sympy as sp

A, B = (2,5,1), (1,5,2)
def parts(w):
    return sum((A if h == "A" else B for h in w), ())

# Independent computation in unshifted x,y,z. Expand one designated factor
# F_i = x_i + u F_j F_k: leave it empty or insert its first maximal child.
@cache
def block(e, r):
    if not r:
        return {e: 1}
    if not any(e):
        return {}
    i = next(i for i in range(3) if e[i])
    rem = list(e)
    rem[i] -= 1
    out = Counter()
    for d, m in block(tuple(rem), r).items():
        v = list(d)
        v[i] += 1
        out[tuple(v)] += m
    for j in range(3):
        rem[j] += (j != i)
    out.update(block(tuple(rem), r-1))
    return dict(out)

points = [(-1,1,1), (-1,2,-1), (-1,6,1), (-1,32,-1), (0,1,1)]
weights = [[sg*n**j*q**(8-j) for j in range(9)] for n,q,sg in points]
def signed(cs):
    return tuple(sum(a*b for a,b in zip(cs,row)) for row in weights)

def compositions(n):
    if not n:
        yield ()
    for h in range(1,n+1):
        for rest in compositions(n-h):
            yield (h,)+rest

t = sp.symbols("t")
def variations(xs):
    s = [1 if v>0 else -1 for v in xs if v]
    return sum(a!=b for a,b in zip(s,s[1:]))

hist, missed, examples, values = Counter(), [], [], []
for prefix in compositions(4):
    for w in map("".join, product("AB", repeat=2)):
        word = prefix+parts(w)
        d = {(1,0,0): 1}
        n, count_num = 0, 1
        for r in word:
            out = Counter()
            for e,m in d.items():
                for v,c in block(e,r).items():
                    out[v] += m*c
            d = out
            n += r
            count_num *= comb(n+r,r)
            assert (1+n)*sum(d.values()) == count_num
        assert n == 20
        cs = tuple(d.get((5,2*j,16-2*j),0) for j in range(9))
        assert cs == cs[::-1] and cs[0]>0
        vals = signed(cs)
        values.append(vals)
        if min(vals)<=0:
            missed.append((prefix,w,vals))
        p = sp.Poly.from_list(cs[::-1],t,domain=sp.QQ)
        st = p.sturm()
        vm = variations([h.LC()*(-1)**h.degree() for h in st])
        vz = variations([h.eval(0) for h in st])
        vp = variations([h.LC() for h in st])
        hist[(p.degree(),vm,vz,vp)] += 1
        if vm-vp < p.degree():
            real = sum(m*h.count_roots(-sp.oo,sp.oo) for h,m in p.sqf_list()[1])
            print("COUNTEREXAMPLE" if real<p.degree() else "repeated roots",
                  word, "i=2", cs, "real with multiplicity",real,flush=True)
        if prefix == (4,) and w == "AB":
            examples.append((word,cs,vals,(vm,vz,vp)))
print("k=2: (degree,V(-inf),V(0),V(+inf)) histogram",dict(hist))
print("k=2: separator misses",len(missed), "first", missed[:1])
print("k=2: signed scaled minima",tuple(map(min,zip(*values))))
print("k=2: example",examples[0],flush=True)

# Check the passing length independently: propagate raw monomials, then take
# binomial differences to reconstruct (x-1)^a. No intermediate shifted jets.
zero = (0,)*9
@cache
def octic(e, tail):
    a,b,c = e
    if b+c>16 or b+c+2*sum(tail)<16:
        return zero
    if not tail:
        assert b+c == 16 and b%2 == 0 and c%2 == 0
        return tuple(int(2*j==b) for j in range(9))
    out = [0]*9
    for d,m in block(e,tail[0]).items():
        v = octic(d,tail[1:])
        if v != zero:
            for j,u in enumerate(v):
                out[j] += m*u
    return tuple(out)

sign_counts, zeros_on, mins, strict_mins = Counter(), set(), [None]*5, [None]*5
for w in map("".join,product("AB",repeat=3)):
    tail = parts(w)
    for a in range(9):
        for b in range(0,17-2*a,2):
            for c in range(b,17-2*a-b,2):
                cs = [0]*9
                for h in range(a+1):
                    v = octic((h,b,c),tail)
                    f = (-1)**(a-h)*comb(a,h)
                    for j in range(9):
                        cs[j] += f*(v[j] if b==c else v[j]+v[8-j])
                assert cs == cs[::-1]
                for j,u in enumerate(signed(cs)):
                    sign_counts[(u>0)-(u<0)] += 1
                    if u == 0:
                        zeros_on.add((a,b,c))
                    if (a,b,c)!=(0,0,0):
                        mins[j] = u if mins[j] is None else min(mins[j],u)
                    if (a,b,c)==(0,0,2):
                        strict_mins[j] = u if strict_mins[j] is None else min(strict_mins[j],u)
print("independent ell=3 signs",dict(sign_counts),"zero states",sorted(zeros_on))
print("min signed scaled values over all nonconstant states",mins)
print("min signed scaled values on y^2+z^2",strict_mins)
```
