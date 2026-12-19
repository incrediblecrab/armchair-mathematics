```python
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
from math import gcd, isqrt, prod
from sympy import factorint, primerange

# Complete quartet lists, including NONsymmetric rank-zero quartets.
# Apply them both to induced quintets and to the four actual pullback masks.
def sq(n):
    return n >= 0 and isqrt(n)**2 == n

def norm(S):
    S = sorted(S)
    m = S[0]
    g = gcd(*(i-m for i in S))
    return tuple((i-m)//g for i in S),m,g

def rev(S):
    return tuple(S[-1]-i for i in reversed(S))

def fits(x,S):
    assert S[0] == 0
    p,d = x.as_integer_ratio()
    if not p:
        return all(sq(S[1]*i) for i in S)
    return all(sq(p*(p+d*i)) for i in S)

@lru_cache(None)
def fac(n):
    assert n
    return tuple((int(p),int(e)) for p,e in factorint(abs(n)).items())

@lru_cache(None)
def chart(p):
    M = 256 if p==2 else p**(3 if p<=7 else 2)
    R = {x*x%M for x in range(M)}
    V = {x*x%M for x in range(0,M,p)}
    return M,R,[(x,x*x%M) for x in R],[(x,x*x%M) for x in V]

@lru_cache(120000)
def loc(p,e,c,f):
    M,R,X,Y = chart(p)
    return (e in R or f in R or
            any((e*x2+c*x+f)%M in R for x,x2 in X) or
            any((e+c*x+f*x2)%M in R for x,x2 in Y))

@lru_cache(None)
def image(c,b):
    D = c*c-4*b
    places = [(p,chart(p)[0]) for p in sorted(
        {2}|{p for v in (b,D) for p,k in fac(v) if p<=101})]
    ds = [1]
    for p,k in fac(b):
        ds += [p*v for v in ds]
    out = []
    for v in ds:
        for e in (v,-v):
            f = b//e
            if e<0 and f<0 and (c<=0 or D<0):
                continue
            if all(loc(p,e%M,c%M,f%M) for p,M in places):
                out.append(e)
                if len(out)==8:
                    break
        if len(out)==8:
            break
    return tuple(sorted(out))

def models(J):
    _,i,j,D = J
    # GJ-X Lemma 7, clearing the middle gap squared.
    roots = (0,i*(D-j),-D*(j-i))
    for r in roots:
        v,w = (r-t for t in roots if t!=r)
        g2 = prod(p**(2*(e//2)) for p,e in fac(gcd(v,w)))
        v,w = v//g2,w//g2
        yield v+w,v*w

PR = tuple(map(int,primerange(3,157)))
@lru_cache(None)
def chi(p):
    q = {x*x%p for x in range(1,p)}
    return [0]+[1 if x in q else -1 for x in range(1,p)]

@lru_cache(None)
def order(p,c,b):
    C = chi(p)
    return p+1+sum(C[x*(x*x+c*x+b)%p] for x in range(p))

@lru_cache(None)
def quartet(J):
    _,i,j,D = J
    sym = i+j==D
    mods = list(models(J))
    c,b = mods[0]
    n = 0
    reductions = []
    for p in PR:
        if b*(c*c-4*b)%p==0:
            continue
        v = order(p,c%p,b%p)
        z = gcd(n,v)
        if z!=n:
            reductions.append((p,v))
        n = z
        # Nonsymmetric quartets have strictly more than the eight
        # trivial points (Corollary 8), so cannot have rank zero here.
        if n==4 or (not sym and n==8):
            return None
        if n==8 and sym:
            break
    cap = max(k for k in (4,8,12,16) if n%k==0)
    if not sym and cap<=8:
        return None
    known = {x for x in (F(0),F(-D)) if fits(x,J)}
    a = ((i+j-D)**2-4*i*j)**2
    q = 8*(i+j-D)*(i-j-D)*(i-j+D)
    if q:
        x = F(a,q)
        assert fits(x,J)
        known.add(x)
    npoints = 8+sum(4 if x in (0,-D) else 8 for x in known)
    if npoints!=cap:
        return None
    for c,b in sorted(mods,key=lambda t:len(fac(t[1]))):
        K = image(c,b)
        if len(K)==8:
            continue
        L = image(-2*c,c*c-4*b)
        if len(K)*len(L)<8:
            # Rank zero. All points accounted for by projective sign
            # choices at the constant slope and at the displayed slopes.
            return tuple(sorted(known)),(c,b,K,L),tuple(reductions),npoints
    return None

exc = {(0,1,2,6,10),(0,3,5,6,10),(0,2,4,5,11),
       (0,2,5,7,11),(0,1,5,8,11),(0,1,6,8,11)}
exc |= {rev(s) for s in exc}
special = (0,13,24,33,49)
short = [(24,1),(120,1),(8,1),(24,25),(120,49),(40,1),(168,1)]

@lru_cache(None)
def quint(T):
    lists = []
    if T[-1]<=11 and T not in exc:
        lists.append({x for q,a in short for x in (F(a,q),-F(a,q)-T[-1])
                      if fits(x,T)})
    if T in (special,rev(special)):
        xs = {F(49,24),F(-49)}
        lists.append(xs if T==special else {-x-T[-1] for x in xs})
    for J in combinations(T,4):
        K,m,g = norm(J)
        r = quartet(K)
        if r is not None:
            lists.append({g*x-m for x in r[0] if fits(g*x-m,T)})
    return tuple(sorted(set.intersection(*lists))) if lists else None

P = [(i,j,i+j,i*j) for i,j in combinations(range(56),2)]
groups = defaultdict(set)
for n,(i,j,s,p) in enumerate(P):
    for k,l,r,v in P[n+1:]:
        B = s-r
        if not B or i in (k,l) or j in (k,l):
            continue
        H = p-v
        if B<0:
            B,H = -B,-H
        d = gcd(B,H)
        B,H = B//d,H//d
        V = (B*i-H)*(B*j-H)
        if V>0 and sq(V):
            groups[H,B,isqrt(V)].update(((i,j),(k,l)))

pulled = Counter()
status = Counter()
shapes = defaultdict(set)
wins = set()
nonempty = set()
for (H,B,U),pairs in groups.items():
    for pp in combinations(sorted(pairs),3):
        S = tuple(sorted(i for pair in pp for i in pair))
        T,m,g = norm([-2*U,2*U]+[B*(i+j)-2*H for i,j in pp])
        xs = quint(T)
        label = "unknown" if xs is None else "nonempty" if xs else "empty"
        status[label] += 1
        shapes[label].add(min(T,rev(T)))
        h,u = F(H,B),F(U,B)
        roots = [("singular",-h)]
        for y in xs or ():
            nonempty.add((T,y))
            t = (g*y-m)/B
            disc = t*t-4*u*u
            if not sq(disc.numerator) or not sq(disc.denominator):
                pulled["nonsquare discriminant"] += 1
                continue
            e = F(isqrt(disc.numerator),isqrt(disc.denominator))
            roots.extend(("regular",z-h) for z in {(t+e)/2,(t-e)/2})
        for kind,x in roots:
            if x<0:
                pulled[kind,"negative original intercept/step"] += 1
                continue
            p,d = x.as_integer_ratio()
            a,q = (p*p,p*d) if p else (0,55)
            if not all(sq(a+q*i) for i in (*S,0,55)):
                pulled[kind,"missing required hit"] += 1
                continue
            hits = tuple((i,isqrt(a+q*i)) for i in range(56) if sq(a+q*i))
            pulled[kind,"endpoint-compatible",len(hits)] += 1
            if len(hits)>=13:
                wins.add((a,q,hits))
assert sum(status.values()) == 3064
print("complete induced lists after general quartet descent:",
      {k:(n,len(shapes[k])) for k,n in status.items()},"(triples, reflection classes)")
print("nonempty finite lists:",sorted((t,str(x)) for t,x in nonempty))
print("pullbacks:",dict(pulled),"wins:",sorted(wins))

shared = (0,1,4,19,29,33,38,46,52,53,55)
for i,j in product((8,12),(30,39)):
    S = tuple(sorted((*shared,i,j)))
    certs = []
    for J in combinations(S,4):
        K,m,g = norm(J)
        r = quartet(K)
        if r is None:
            continue
        xs,descent,red,n = r
        actual = tuple(g*x-m for x in xs)
        possible = [x for x in actual if x>=0 and fits(x,S)]
        certs.append((J,K,tuple(map(str,xs)),tuple(map(str,actual)),possible,
                      descent,red,n))
    print("lift",i,j,"quartets with complete lists",len(certs),
          "first certificate (original, normalized, normalized x, original x,"
          " whole-mask x, descent, reductions, group size):",certs[:1])
print("induced quintet itself:",quint((0,1,49,51,65)),
      "(None means unresolved, never an exclusion)")
```
