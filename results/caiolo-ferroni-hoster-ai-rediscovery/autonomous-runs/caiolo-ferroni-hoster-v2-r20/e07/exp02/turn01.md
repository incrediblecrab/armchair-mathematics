```python
from math import comb, gcd
from functools import cache
from itertools import accumulate
from collections import Counter
from fractions import Fraction

# Combining Props. 4.6 and 4.7: for a proper flat of corank d,
# multiply its augmented F by (-1)^(d+1) times 1+...+x^(d-1)
# for H, or times 1+...+x^d for F.
def assemble(r, lowers, augmented):
    diff = [0] * (r + int(augmented) + 1)
    for count, F in lowers:
        d = r - len(F) + 1
        assert d > 0 and count >= 0
        w = count if d % 2 else -count
        for j, v in enumerate(F):
            diff[j] += w*v
            diff[j+d+int(augmented)] -= w*v
    p = tuple(accumulate(diff))
    assert p[-1] == 0 and p[:-1] == p[-2::-1]
    return p[:-1]

@cache
def boolean(f):
    if not f:
        return (1,)
    return assemble(f, ((comb(f,i), boolean(i)) for i in range(f)), True)

# Free rank f direct-summed with a single circuit on m points.
@cache
def circuit(f, m, augmented=True):
    lower = [(comb(f,i)*comb(m,j), boolean(i+j))
             for i in range(f+1) for j in range(m-1)]
    lower += [(comb(f,i), circuit(i,m)) for i in range(f)]
    return assemble(f+m-1, lower, augmented)

def gamma(h):
    D = len(h)-1
    rem = list(h)
    g = []
    for j in range(D//2+1):
        u = rem[j]
        g.append(u)
        for k in range(D-2*j+1):
            rem[j+k] -= u*comb(D-2*j,k)
    assert not any(rem)
    return tuple(g)

def family(a,b,c,t):
    n = a+b+c
    lines = Counter((a,b,c))
    lines[3] += t
    lower = []
    for k in range(4,n+1):
        count = comb(n,k) - sum(v*(comb(l,k)+(n-l)*comb(l,k-1))
                                for l,v in lines.items())
        if count:
            lower.append((count, boolean(n-k)))
    for l,v in lines.items():
        for k in range(3,l+1):
            lower.append((v*comb(l,k), circuit(l-k,n-l)))
    g = gamma(assemble(n-3,lower,False))
    # Independently, the dual absolute Mobius number is the signed
    # independence count of the primal.
    assert g[0] == comb(n-1,3)-sum(v*comb(l,3) for l,v in lines.items())
    return g

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    h = gcd(*p)
    return [v//h for v in p]

def sturm(g):
    p = primitive(list(g))
    seq = [p, primitive([i*p[i] for i in range(1,len(p))])]
    while seq[-1]:
        a, b = seq[-2][:], seq[-1]
        while len(a) >= len(b):
            k = len(a)-len(b)
            u, v = abs(b[-1]), a[-1]*(1 if b[-1]>0 else -1)
            a = [u*w for w in a]
            for j,w in enumerate(b):
                a[k+j] -= v*w
            a = primitive(a)
        seq.append([-w for w in a])
    seq.pop()
    def variations(vals):
        s = [v>0 for v in vals if v]
        return sum(i!=j for i,j in zip(s,s[1:]))
    return (len(p)-1, len(p)-len(seq[-1]),
            variations(q[-1]*(-1)**(len(q)-1) for q in seq),
            variations(q[0] for q in seq), variations(q[-1] for q in seq))

def sign_at(g, x):
    u,v = x.as_integer_ratio()
    s, den = g[-1], 1
    for w in reversed(g[:-1]):
        den *= v
        s = s*u+w*den
    return (s>0)-(s<0)

def separators(p,q):
    # From zero toward -infinity; the final sign comes from the leading term.
    assert min(p[0],q[0],p[-1],q[-1]) > 0
    for subdivisions in (1, 8, 32):
        points = []
        want = -1
        for e in range(-64,17):
            for j in range(subdivisions):
                x = -(Fraction(2)**e)*Fraction(subdivisions+j,subdivisions)
                if sign_at(p,x) == sign_at(q,x) == want:
                    points.append(x)
                    want = -want
                    if len(points) == len(p)-2:
                        return points
    return None

total = roots = 0
for a,b in [(3,5),(5,8),(8,8)]:
    for c in (b,2*b,3*b):
        r, T = a+b+c-3, a*b
        p, q = family(a,b,c,0), family(a,b,c,1)
        slope = tuple(y-x for x,y in zip(p,q))
        old = gamma(circuit(1,r,False))
        relaxed = gamma(circuit(0,r+1,False))
        assert slope == tuple(x-y for x,y in zip(old,relaxed))
        end = family(a,b,c,T)
        assert end == tuple(x+T*y for x,y in zip(p,slope))
        stats = Counter()
        for t in range(T+1):
            g = tuple(x+t*y for x,y in zip(p,slope))
            key = sturm(g)
            stats[key] += 1
            d,sq,vm,v0,vp = key
            if vm-v0 != sq and stats[key] == 1:
                print("CANDIDATE", (a,b,c,t), "gamma ascending", g, "Sturm", key)
            total += 1
            roots += vm-v0
        sep = separators(p,end)
        print((a,b,c), "rank",r,"(degree,sqfree degree,V-,V0,V+) -> count",
              dict(stats), "G0(0),GT(0)",(p[0],end[0]),
              "negative slope entries", sum(s<0 for s in slope), "/",len(slope),
              "common separators", None if sep is None else len(sep), flush=True)
        if (a,b,c)==(3,5,5):
            print("G0, slope, GT:",p,slope,end)
            print("interior separators:",None if sep is None else list(map(str,sep)))
print("TOTAL parameter tuples, distinct negative gamma roots counted with tuple multiplicity:",total,roots)
```
