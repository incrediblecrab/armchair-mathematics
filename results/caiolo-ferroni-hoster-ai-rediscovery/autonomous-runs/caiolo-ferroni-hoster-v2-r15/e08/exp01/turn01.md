```python
from math import comb, gcd
from functools import cache, reduce
from fractions import Fraction
from collections import Counter
import random
import numpy as np
import sympy as sp

# All polynomial tuples below are integer gamma coefficients, constant first.
# For a rank gap k, A=(-1)^k(1+...+x^k), V=(-x)^k.
# The twisted kernel is V^{-1}Z, Z=(-1)^k, hence H*=A^{-1}V.
# In the bottom row of A^{-1}, a proper subflat contributes -A times
# its previously computed entry. For H* at the top it contributes V-A.
@cache
def factor(k, augmented):
    m = k if augmented else k-1
    return tuple((-1)**(k+1+j)*comb(m-j,j) for j in range(m//2+1))

@cache
def term(k, augmented, p):
    f = factor(k, augmented)
    a = [0]*(len(f)+len(p)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(p):
            a[i+j] += x*y
    return tuple(a)

def add(a,p,m):
    for i,x in enumerate(p):
        a[i] += m*x

@cache
def boolean(q):
    if not q:
        return (1,)
    a = [0]*(q//2+1)
    for i in range(q):
        add(a,term(q-i,True,boolean(i)),comb(q,i))
    return tuple(a)

@cache
def uniform(r,n):
    a = [0]*((r-1)//2+1)
    for q in range(r):
        add(a,term(r-q,False,boolean(q)),comb(n,q))
    return tuple(a)

# Bottom-row augmented entry on U_{c,h} direct sum a Boolean b-set.
@cache
def saturated(c,h,b):
    q = c+b
    a = [0]*(q//2+1)
    for i in range(c):
        for j in range(b+1):
            add(a,term(q-i-j,True,boolean(i+j)),comb(h,i)*comb(b,j))
    for j in range(b):
        add(a,term(b-j,True,saturated(c,h,j)),comb(b,j))
    return tuple(a)

@cache
def change_per_outside_set(r,c,h,b):
    a = list(term(r-c-b,False,saturated(c,h,b)))
    a += [0]*((r-1)//2+1-len(a))
    for i in range(c,min(h,r-b-1)+1):
        add(a,term(r-i-b,False,boolean(i+b)),-comb(h,i))
    return tuple(a)

@cache
def delta(r,n,c,h):
    a = [0]*((r-1)//2+1)
    for b in range(r-c):
        add(a,change_per_outside_set(r,c,h,b),comb(n-h,b))
    return tuple(a)

def plus(p,q):
    return tuple(a+b for a,b in zip(p,q))

assert uniform(3,4) == (3,5)
for r in (9,11,13):
    for h in (2,r,2*r-r+1):
        assert plus(uniform(r,2*r),delta(r,2*r,1,h)) == uniform(r,2*r-h+1)

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if p:
        g = reduce(gcd,p,0)
        if g > 1:
            p = [x//g for x in p]
    return p

def sign(x):
    return (x>0)-(x<0)

def variations(s):
    s = [x for x in s if x]
    return sum(a!=b for a,b in zip(s,s[1:]))

@cache
def sturm(g):
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a]
    while b:
        seq.append(b)
        w = a[:]
        while len(w)>=len(b):
            shift = len(w)-len(b)
            u,v = abs(b[-1]),sign(b[-1])*w[-1]
            w = [x*u for x in w]
            for i,y in enumerate(b):
                w[i+shift] -= v*y
            w = primitive(w)
        a,b = b,[-x for x in w]
    if len(seq[-1])>1:
        x = sp.Symbol("t")
        p = sp.Poly.from_list(list(reversed(g)),x,domain=sp.ZZ).sqf_part()
        return sturm(tuple(map(int,reversed(p.all_coeffs()))))
    return (len(seq[0])-1,
            variations([sign(p[-1])*(-1)**(len(p)-1) for p in seq]),
            variations([sign(p[0]) for p in seq]),
            variations([sign(p[-1]) for p in seq]))

assert sturm((1,2,1)) == (1,1,0,0)
assert sturm((1,0,1))[1]-sturm((1,0,1))[3] == 0

def numerical_roots(g):
    if min(g)<=0:
        return None
    z = np.roots(np.array(g[::-1],dtype=float))
    if any(v.real>=0 or abs(v.imag)>1e-9*abs(v.real) for v in z):
        return None
    return sorted(float(v.real) for v in z)

def evalsign(g,t):
    a,b = t.numerator,t.denominator
    y,power = g[-1],1
    for v in reversed(g[:-1]):
        power *= b
        y = y*a+v*power
    return sign(y)

def rational_between(lo,hi):
    if not lo<hi:
        return None
    mid = Fraction((lo+hi)/2)
    for bound in (8,32,128,512,2048,8192,65536,2**24):
        t = mid.limit_denominator(bound)
        if lo<float(t)<hi:
            return t
    return mid

# Stronger than sampling: the affected (r-1)-subsets for different supports
# are disjoint. With N=C(n,r-1) and m the affected count, use the outer
# hull vertices G_U+(N/m)*delta. A failed hull vertex is NOT a matroid hit.
def hull_test(r,n):
    d = (r-1)//2
    u,N = uniform(r,n),comb(n,r-1)
    vertices = [u]
    lows,highs = [float("inf")]*d,[-float("inf")]*d
    bad = None
    for c in range(1,r):
        for h in range(c+1,n-r+c+1):
            m = sum(comb(h,i)*comb(n-h,r-1-i) for i in range(c,r))
            v = tuple(m*a+N*b for a,b in zip(u,delta(r,n,c,h)))
            vertices.append(v)
            if bad is None and (v[-1]<=0 or v[0]<=0):
                bad = ("endpoint",c,h)
    if bad:
        return len(vertices),None,bad
    for j,v in enumerate(vertices):
        z = numerical_roots(v)
        if z is None:
            return len(vertices),None,("vertex",j,sturm(v))
        lows = list(map(min,lows,z))
        highs = list(map(max,highs,z))
    cuts = [rational_between(highs[i],lows[i+1]) for i in range(d-1)]
    if None in cuts:
        return len(vertices),None,("no common gap",cuts.index(None))
    if not all(evalsign(v,t)==(-1)**(d-i-1)
               for v in vertices for i,t in enumerate(cuts)):
        return len(vertices),None,("cut sign",)
    return len(vertices),tuple(map(str,cuts)),None

def grown(r,n,pack,rng):
    if not pack:
        c = rng.randrange(1,r)
        e = rng.choice((1,rng.randint(1,n-r),rng.randint(1,n-r),n-r-1))
        return ((c,sum(1<<j for j in rng.sample(range(n),c+e))),)
    mincap = max(1,r-min(c for c,H in pack))
    emax = n-r-max(H.bit_count()-c for c,H in pack)
    if emax<1:
        return None
    for _ in range(16):
        c = rng.choice((r-1,rng.randint(mincap,r-1),mincap))
        e = rng.choice((1,rng.randint(1,emax),rng.randint(1,emax),emax))
        h = c+e
        ca,A = rng.choice(pack)
        left = [j for j in range(n) if (A>>j)&1]
        right = [j for j in range(n) if not ((A>>j)&1)]
        hi,lo = c+ca-r,max(0,h-len(right))
        if hi<lo:
            continue
        k = rng.choice((hi,hi,max(lo,hi-1),rng.randint(lo,hi)))
        H = sum(1<<j for j in rng.sample(left,k)+rng.sample(right,h-k))
        if all((H&B).bit_count()<=c+cb-r for cb,B in pack):
            return pack+((c,H),)
    return None

def search(r,n):
    rng = random.Random(773000*r+n)
    u = uniform(r,n)
    cache_scores = {}
    counts = Counter()
    best = None

    def assess(pack):
        nonlocal best
        p = list(u)
        for c,H in pack:
            add(p,delta(r,n,c,H.bit_count()),1)
        p = tuple(p)
        if p not in cache_scores:
            sd,vm,v0,vp = cert = sturm(p)
            counts[cert] += 1
            if vm-vp<sd or v0-vp>0:
                print("PROVISIONAL HIT; REQUIRES FULL-LATTICE CHECK",
                      r,n,[(c,hex(H)) for c,H in pack],p,cert,flush=True)
                raise SystemExit
            z = numerical_roots(p)
            score = 0. if z is None else min((b-a)/abs(a) for a,b in zip(z,z[1:]))
            cache_scores[p] = score
        score = cache_scores[p]
        if (best is None or score<best[0]) and any(
                c!=cb and H&B for j,(c,H) in enumerate(pack) for cb,B in pack[:j]):
            best = (score,tuple((c,hex(H)) for c,H in pack),p,sturm(p))
        return score

    for restart in range(18):
        pack = grown(r,n,(),rng)
        for _ in range(rng.randrange(1,7)):
            q = grown(r,n,pack,rng)
            if q is not None:
                pack = q
        assess(pack)
        for step in range(20):
            choices = []
            for _ in range(7):
                base = pack
                op = rng.randrange(4)
                if base and op>=2:
                    j = rng.randrange(len(base))
                    base = base[:j]+base[j+1:]
                q = base if op==3 else grown(r,n,base,rng)
                if q is not None and q!=pack:
                    choices.append((assess(q),q))
            if choices:
                pack = (rng.choice(choices) if rng.random()<0.17 else min(choices))[1]
    return len(cache_scores),dict(counts),best

for r in (9,11,13):
    passed,failed,examples = [],[],{}
    nv = 0
    for n in range(2*r,6*r+1):
        k,cuts,bad = hull_test(r,n)
        nv += k
        if bad:
            failed.append((n,bad))
        else:
            passed.append(n)
            if n in (2*r,4*r,6*r) or len(passed)==1:
                examples[n] = cuts
    print("HULL",r,"vertices",nv,"certified n",passed,
          "uncertified",failed[:4],"total uncertified",len(failed),
          "sample exact cuts",examples,flush=True)
    for n in (2*r,4*r,6*r):
        number,certs,best = search(r,n)
        print("PACKINGS",r,n,"distinct G",number,
              "(squarefree degree,V-inf,V0,V+inf):counts",certs,
              "closest unequal overlapping (relative gap,caps/masks,G,Sturm)",best,
              flush=True)
```
