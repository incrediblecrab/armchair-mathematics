```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from math import gcd, isqrt
from time import monotonic
from threading import Timer
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType

# Exploit the enormous height forced in turn 7. Two different square
# quartets on the same rank-one curve have nearly equal canonical heights:
# their x-coordinates are bounded-coefficient Mobius functions of s=q/a.
# At enormous height this forces equal absolute free coefficients, hence
# equality of x([24]P) (Mazur, since there is full rational 2-torsion).
# Distinct quartets give different rational functions x([24]P): their
# simple poles are precisely the four branch places s=-1/i (infinity for
# i=0). Test whether this obstruction can cover EVERY anchored 13-mask.
# This is a combinatorial coverage test; a leftover mask is not a slope.

start = monotonic()
@lru_cache(None)
def primes(n):
    ps = []
    t = n
    p = 2
    while p*p <= t:
        if t % p == 0:
            ps.append(p)
            while t % p == 0: t //= p
        p += 1
    if t > 1: ps.append(t)
    return tuple(ps)

@lru_cache(None)
def sqpart(n):
    return max(j*j for j in range(1,isqrt(n)+1) if n%(j*j)==0)

def key(I):
    i,j,k,l = I
    A,B = (j-i)*(l-k),(l-i)*(k-j)
    g = sqpart(gcd(A,B))
    return A//g,B//g

groups = defaultdict(list)
span = {}
for I in combinations(range(55),4):
    K = key(I)
    groups[K].append(I)
    i,j,k,l = I
    L = (l-i)//gcd(j-i,k-i,l-i)
    span[K] = min(L,span.get(K,55))

@lru_cache(None)
def sqsets(p,m):
    return (frozenset(x*x%m for x in range(m)),
            frozenset(x*x%m for x in range(0,m,p)))

@lru_cache(maxsize=200000)
def local(k,a,h,p,m):
    sq,nonunit = sqsets(p,m)
    return (any(((k*t+a)*t+h)%m in sq for t in sq) or
            any(((h*t+a)*t+k)%m in sq for t in nonunit))

def image_size(a,b,mods):
    ks = [1]
    for p in primes(abs(b)): ks += [p*k for k in ks]
    if b<0 or (a>0 and a*a>=4*b): ks += [-k for k in ks]
    return sum(all(local(k%m,a%m,(b//k)%m,p,m) for m,p in mods)
               for k in ks)

def rank_bound(K):
    A,B = K
    mods = []
    for p in primes(2*A*B*(A+B)):
        top = 256 if p==2 else (243 if p==3 else max(125,p*p))
        m = p
        while m<=top:
            mods.append((m,p))
            m *= p
    mods.sort()
    best = 99
    roots = (0,A,-B)
    for r in roots:
        h,j = [z-r for z in roots if z!=r]
        a,b = -h-j,h*j
        i = image_size(a,b,mods)
        if i >= 4*(1<<best): continue
        j = image_size(-2*a,a*a-4*b,mods)
        best = min(best,(i*j).bit_length()-3)
        if best==0: break
    return best

bounds = {}
for K in sorted(groups,key=lambda K:(span[K],-len(groups[K]),K)):
    if monotonic()-start > 64: break
    bounds[K] = rank_bound(K)
print("curve keys classified",len(bounds),"of",len(groups),
      "rank-upper histogram",sorted(Counter(bounds.values()).items()),
      "quartets by rank upper",sorted(Counter(
          {r:sum(len(groups[K]) for K in bounds if bounds[K]==r)
           for r in set(bounds.values())}).items()),flush=True)

solver = Glucose4()
topid = 55
def card(lits,bound,atleast=False):
    global topid
    method = CardEnc.atleast if atleast else CardEnc.atmost
    z = method(lits=lits,bound=bound,top_id=topid,encoding=EncType.seqcounter)
    topid = max(topid,z.nv)
    solver.append_formula(z.clauses)

card(list(range(1,56)),13,True)
card(list(range(1,56)),13)
# Known subwindow bounds, applied equally to dilated progressions.
for L in (7,12,15,22,26,35,40,51):
    cap = sum(isqrt(1+24*i)**2==1+24*i for i in range(L))
    for g in range(1,54//(L-1)+1):
        for i in range(55-(L-1)*g):
            card([1+i+j*g for j in range(L)],cap)
for K,r in bounds.items():
    if r==0:
        for I in groups[K]: solver.add_clause([-1-i for i in I])

installed = set()
def install(K):
    global topid
    if K in installed: return
    installed.add(K)
    inds = []
    for I in groups[K]:
        topid += 1
        inds.append(topid)
        solver.add_clause([-1-i for i in I]+[topid])
    card(inds,1)

for d,e in [(1,53),(1,52),(2,53)]:
    assumptions = [1,1+d,1+e,55]
    stop = min(start+286,monotonic()+70)
    iterations = 0
    while monotonic()<stop:
        timer = Timer(max(.05,stop-monotonic()),solver.interrupt)
        timer.start()
        try:
            ok = solver.solve_limited(assumptions=assumptions,expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            solver.clear_interrupt()
        if ok is None: break
        if not ok:
            print("anchors",(d,e),"UNSAT: rank-zero and repeated rank-one"
                  " quartet obstruction covers all 13-masks;",
                  "rank-one groups installed",len(installed),flush=True)
            break
        S = sorted(t-1 for t in solver.get_model() if 1<=t<=55)
        assert len(S)==13
        seen = Counter(key(I) for I in combinations(S,4))
        trouble = [K for K,n in seen.items() if n>=2 and bounds.get(K)==1]
        if not trouble:
            print("anchors",(d,e),"unexcluded mask",S,
                  "unclassified repeated keys",sum(K not in bounds and n>=2
                                                    for K,n in seen.items()),
                  "classified rank >=2 repeated keys",
                  sum(bounds.get(K,0)>=2 and n>=2 for K,n in seen.items()),
                  flush=True)
            break
        iterations += 1
        assert all(K not in installed for K in trouble)
        for K in trouble: install(K)
    if monotonic()>=stop or ok is None:
        print("anchors",(d,e),"coverage unfinished; refinement iterations",
              iterations,"installed groups",len(installed),flush=True)
solver.delete()
```
