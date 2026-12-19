```python
from math import comb
from functools import cache
from fractions import Fraction
from itertools import product

# x,y,z mark ee,oe,odd. Appending a maximal-label block, with u
# marking its size, substitutes X=x+u*Y*Z, Y=y+u*X*Z, Z=z+u*X*Y.
# Indeed the first appended child toggles the parent's degree parity;
# an odd-degree parent of either level gets the substitution z+u*X*Y.
# Set J=(y+z)^2/4, K=-(y-z)^2/4. Then J'=J/(1-u*X)^2,
# K'=K/(1+u*X)^2, X=x+u*(J'+K'). Total J,K degree never drops.
LIMIT = 60

@cache
def D(l, m, r):
    # [u^r](1-u)^(-l)(1+u)^(-m), by logarithmic differentiation
    if r < 0:
        return 0
    if r == 0:
        return 1
    v = (l-m)*D(l,m,r-1) + (r-2+l+m)*D(l,m,r-2)
    assert v % r == 0
    return v // r

def append(states, vertices, r, final=False):
    out = {}
    for (a,b), weight in states.items():
        h = vertices - 2*(a+b)  # power of x
        for n in range(4-a-b if final else 0, min(4-a-b,r)+1):
            if h+r < 2*n:
                continue
            for j in range(n+1):
                A, B = a+j, b+n-j
                if n == 0:
                    v = D(2*A,2*B,r)
                else:
                    # Lagrange inversion in X-x, selecting j new J's
                    # and n-j new K's, followed by extraction of u^r.
                    v = (h*D(2*A,2*B,r-n)
                         + 2*a*D(2*A+1,2*B,r-n-1)
                         - 2*b*D(2*A,2*B+1,r-n-1))
                    v *= comb(n,j)*comb(h+r-n-1,n-1)
                    assert v % n == 0
                    v //= n
                if v:
                    out[A,B] = out.get((A,B),0) + weight*v
    return {k:v for k,v in out.items() if v}

@cache
def base(p):
    return append(append({(0,0):1},1,p),p+1,1)

@cache
def basis(a,b,k):
    return (-1)**b * sum(
        (-1)**(k-j)*comb(2*a,j)*comb(2*b,k-j)
        for j in range(max(0,k-2*b),min(k,2*a)+1)
    )

@cache
def coeffs(p,q):
    # ee=N-7 iff oe+odd=8; thus exactly J,K degree four.
    row = append(base(p),p+2,q,True)
    c = []
    for k in range(9):
        v = sum(w*basis(a,b,k) for (a,b),w in row.items())
        assert v % 256 == 0
        c.append(v//256)
    assert not any(c[1::2]) and c == c[::-1] and min(c) >= 0
    return tuple(c[::2])

@cache
def disc(p,q):
    a,b,c,_,_ = coeffs(p,q)
    # Gamma polynomial A+B*s+C*s^2 for s=t/(1+t)^2.
    A,B,C = a,b-4*a,c-2*b+2*a
    assert min(A,B,C) >= 0
    return B*B-4*A*C

# Independent direct enumeration: a nonempty binary-encoded forest
# has the smallest label at its root, with the remaining multiset
# divided between its children-forest and its following-siblings forest.
@cache
def forests(m):
    if not any(m):
        return ((),)
    j = next(i for i,v in enumerate(m) if v)
    rest = list(m)
    rest[j] -= 1
    out = []
    for l in product(*(range(v+1) for v in rest)):
        r = tuple(v-w for v,w in zip(rest,l))
        for children in forests(l):
            for siblings in forests(r):
                out.append((children,)+siblings)
    return tuple(out)

def stats(children,level=0):
    e = int(level%2 == 0 and len(children)%2 == 0)
    o = int(level%2 == 1 and len(children)%2 == 0)
    for child in children:
        f,g = stats(child,level+1)
        e,o = e+f,o+g
    return e,o

for p,q in [(2,5),(5,2)]:
    direct = [0]*5
    for tree in forests((p,1,q)):
        e,o = stats(tree)
        if e//2 == 0:
            direct[o//2] += 1
    assert tuple(direct) == coeffs(p,q)
    print("direct check p,q,row,Delta:",p,q,direct,disc(p,q))
forests.cache_clear()

tested = []
for p in range(1,LIMIT+1):
    for q in range(1+(p%2),LIMIT+1,2):
        if p+q < 7 or (p+q)%2 == 0:
            continue
        d = disc(p,q)
        if d < 0:
            print("COUNTEREXAMPLE p,q,N,i,row,Delta:",
                  p,q,p+q+1,(p+q+1)//2-4,coeffs(p,q),d)
            raise SystemExit
        tested.append((p,q))
assert {p%2 for p,q in tested} == {0,1}
print("finite tests:",len(tested),"minimum Delta:",
      min((disc(p,q),p,q) for p,q in tested))
def margin(p,q):
    a,b,c,_,_ = coeffs(p,q)
    return Fraction(disc(p,q),(b-4*a)**2)
print("minimum relative margin Delta/B^2:",
      min((margin(p,q),p,q,coeffs(p,q)) for p,q in tested if coeffs(p,q)[1]>4*coeffs(p,q)[0]))

# Try certifying the entire quadrant, not merely selected rays.
# By the core degree bound, Delta has degree <=20 in each tail
# coordinate at fixed parity. Mixed forward differences at the
# corner are coefficients in the nonnegative binomial basis.
def fd(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

for cutoff in (12,16):
    boxes = [[k] for k in range(1,cutoff)]
    boxes += [list(range(k,k+43,2)) for k in (cutoff,cutoff+1)]
    certified = 0
    failures = []
    types = {}
    for P,Q in product(boxes,repeat=2):
        p,q = P[0],Q[0]
        if (p+q)%2 == 0 or p+q < 7:
            continue
        rows = [fd([disc(i,j) for j in Q]) for i in P]
        diffs = list(map(fd,map(list,zip(*rows))))
        if len(P)>1:
            assert not any(col[21] for col in diffs)
        if len(Q)>1:
            assert not any(diffs[21])
        neg = [(i,j,v) for j,col in enumerate(diffs)
               for i,v in enumerate(col) if v<0]
        if neg:
            failures.append((p,q,neg[0]))
        else:
            certified += 1
            key = (len(P)>1,len(Q)>1)
            types[key] = types.get(key,0)+1
    print("cutoff,certified,types,uncertified:",cutoff,certified,types,len(failures))
    if not failures:
        print("ALL PARAMETERS CERTIFIED; examples:",
              [(p,q,coeffs(p,q),disc(p,q)) for p,q in ((12,13),(13,12),(21,40))])
        break
    print("first uncertified corners and negative Newton coefficients:",failures[:6])
```
