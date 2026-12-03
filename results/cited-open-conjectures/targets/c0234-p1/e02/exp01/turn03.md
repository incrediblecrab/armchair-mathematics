```python
from random import Random
from time import monotonic
from sympy.polys.galoistools import gf_factor
from sympy.polys.domains import ZZ

# F5. Index the two half-walk enumerations independently by polynomial rows:
# (A,B) for L-start, (D,C/t) for R-start. In either enumeration the first
# increment adds d times row entry 1 to entry 2; the second adds dt times
# entry 2 to entry 1. Leading coefficients therefore decode the entire word.
# The determinant gives a sieve for pairs of indices with equal endpoints.
p = 5
inv = [0,1,3,2,4]

def trim(f):
    while f and not f[-1]:
        f.pop()
    return f

def mul(f,g):
    r = [0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            r[i+j] += x*y
    return trim([a%p for a in r])

def scale(f,c):
    return [c*x%p for x in f]

def subtract(f,g,c,shift):
    r = f[:]
    for j,x in enumerate(g):
        r[j+shift] = (r[j+shift]-c*x)%p
    return trim(r)

def quotient(f,g):
    r = f[:]
    out = [0]*(len(f)-len(g)+1)
    while len(r)>=len(g):
        j = len(r)-len(g)
        out[j] = r[-1]*inv[g[-1]]%p
        r = subtract(r,g,out[j],j)
    assert not r
    return out

def divisors(f,degree):
    _, factors = gf_factor([ZZ(x) for x in f[::-1]],p,ZZ)
    factors = [([int(x) for x in g[::-1]],e) for g,e in factors]
    remaining = [0]*(len(factors)+1)
    for j in reversed(range(len(factors))):
        g,e = factors[j]
        remaining[j] = remaining[j+1]+e*(len(g)-1)
    def visit(j,d,a):
        if not d:
            yield a
        elif d<=remaining[j]:
            g,e = factors[j]
            m = len(g)-1
            for i in range(min(e,d//m)+1):
                yield from visit(j+1,d-i*m,a)
                if i < min(e,d//m):
                    a = mul(a,g)
    yield from visit(0,degree,[1])

def decode(a,b,n):
    back = []
    for j in range(n,0,-1):
        if len(a)!=j//2+1 or len(b)!=(j+1)//2:
            return None
        if j%2:
            d = b[-1]*inv[a[-1]]%p
            b = subtract(b,a,d,0)
        else:
            d = a[-1]*inv[b[-1]]%p
            a = subtract(a,b,d,1)
        back.append(d)
    assert a==[1] and not b and all(back)
    return back[::-1]

def move(edge,left,d):
    l,r = edge
    k = len(l)-1
    if left:
        x = (l[0]+d)%p
        l = [x,(r[0]*x-r[2])%p]+[0]*(k-1)
    else:
        r = [(r[0]+d)%p,0]+[0]*(k-1)
    for i in range(2,k+1):
        rhs = r[0]*l[i-2] if i%4>=2 else l[0]*r[i-2]
        if left:
            l[i] = (rhs-r[i])%p
        else:
            r[i] = (rhs-l[i])%p
        assert (l[i]+r[i]-rhs)%p==0
    assert l[1]==l[2] and r[1]==0
    return l,r

def certify(n,w,z):
    k = 2*n-4
    zero = ([0]*(k+1),[0]*(k+1))
    def walk(v,left):
        e = zero
        for d in v:
            e = move(e,left,d)
            left = not left
        return e
    assert walk(w,True)==walk(z,False)
    v = w+[(-x)%p for x in reversed(z)]
    e = zero
    vertices = set()
    for i,d in enumerate(v):
        assert d
        left = i%2==0
        vertices.add((left,tuple(e[1] if left else e[0])))
        e = move(e,left,d)
    assert e==zero and len(vertices)==2*n
    return ''.join(map(str,v))

def indices(n,rng):
    h = n//2
    nz = lambda: rng.randrange(1,p)
    if n%2==0:
        # L full diagonals D+a*t^h,D; R full diagonals D,D+a*t^h.
        # Off-diagonals B,C must agree, hence B*(C/t)=(A*D-1)/t.
        D = [1]+[rng.randrange(p) for _ in range(h-2)]+[nz()]
        A = D+[nz()]
        product = mul(A,D)[1:]
        for B in divisors(product,h-1):
            yield (A,B),(A,quotient(product,B))
    else:
        # L: B=G+b*t^h, C=s*t*G. R: B=G, C=s*t*(G+b*t^h).
        # The retained off-diagonals agree, and both require A*D=1+B*C.
        G = [rng.randrange(p) for _ in range(h-1)]+[nz()]
        B = G+[nz()]
        S = scale(B,nz())
        product = [1]+mul(G,S)
        for f in divisors(product,h):
            A = scale(f,inv[f[0]])
            yield (A,B),(quotient(product,A),S)

start = monotonic()
for n in [19,21,22,23]+list(range(24,46)):
    rng = Random(502300+n)
    cutoff = min(start+260,monotonic()+15)
    trials = pairs = 0
    found = False
    while monotonic()<cutoff and not found:
        trials += 1
        for lrow,rrow in indices(n,rng):
            pairs += 1
            w = decode(*lrow,n)
            if w is None:
                continue
            z = decode(*rrow,n)
            assert z is not None
            v = certify(n,w,z)
            print(f"HIT q=5 n={n} k={2*n-4} polys={trials} row_pairs={pairs} "
                  f"vertices={2*n} final=zero word={v}",flush=True)
            found = True
            break
    if not found:
        print(f"PARTIAL q=5 n={n} polys={trials} row_pairs={pairs}; no zero count",flush=True)
    if monotonic()>=start+260:
        break
```
