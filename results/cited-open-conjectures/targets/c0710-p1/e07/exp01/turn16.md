```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

cut = 1 << 20
S = (0,1,2,7,15,23,24,34,38,45,52,53,55)

def normal(J):
    t = min(J)
    d = gcd(*(j-t for j in J))
    return t, d, tuple(sorted((j-t)//d for j in J))

def rev(I):
    return tuple(I[-1]-x for x in reversed(I))

def canon(J):
    I = normal(J)[2]
    return min(I,rev(I))

def square(n):
    return n >= 0 and isqrt(n)**2 == n

@lru_cache(None)
def primes(n):
    n = abs(n)
    out = []
    p = 2
    while p*p <= n:
        if n%p == 0:
            out.append(p)
            while n%p == 0: n //= p
        p += 1
    if n > 1: out.append(n)
    return tuple(out)

@lru_cache(None)
def charts(p):
    M = 256 if p == 2 else 81 if p == 3 else p*p
    V = [(pow(x,4,M), x*x%M) for x in range(M)]
    return M, {v for u,v in V}, V, V[::p]

def possible(A,B,d,p):
    M,Q,T,Tp = charts(p)
    a,b,c = d%M,A%M,(B//d)%M
    return (any((a*u+b*v+c)%M in Q for u,v in T) or
            any((c*u+b*v+a)%M in Q for u,v in Tp))

def upper(A,B,ps):
    ds = [1]
    for p in primes(B): ds += [p*d for d in ds]
    return tuple(d for u in ds for d in (u,-u)
                 if not (d<0 and (A*A<4*B or (A<=0 and B>0)))
                 and all(possible(A,B,d,p) for p in ps))

def rankzero(roots):
    for i,e in enumerate(roots):
        j,k = roots[(i+1)%3],roots[(i+2)%3]
        A,B = 2*e-j-k,(e-j)*(e-k)
        BB = A*A-4*B
        ps = primes(2*B*BB)
        D,E = upper(A,B,ps),upper(-2*A,BB,ps)
        assert len(D)*len(E)>=4
        if len(D)*len(E)==4: return i,D,E

sym = {}
for c in range(3,57):
    for a in range(1,(c+1)//2):
        b = c-a
        if gcd(a,b)>1: continue
        cert = rankzero((0,-a*a,-b*b))
        if cert: sym[(0,a,b,c)] = cert

# In the nonsymmetric square-index family, count the torsion rather than
# merely assuming that rank zero means no nonconstant progressions.
ex = {}
for a,b in combinations(range(1,8),2):
    if gcd(a,b)>1 or (a+b)**2>56: continue
    I = (0,a*a,b*b,(a+b)**2)
    _,i,j,c = I
    A,B = i*(c-j), j*(c-i)
    cert = rankzero((0,-A,-B))
    if not cert: continue
    orders = []
    for p in (17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79):
        if A*B*(A-B)%p == 0: continue
        N = 1 + sum(1 if (v:=x*(x+A)*(x+B)%p)==0 else
                    2 if pow(v,(p-1)//2,p)==1 else 0 for x in range(p))
        orders.append(N)
        if gcd(*orders)==12: break
    assert gcd(*orders)==12
    # Eight constant sign points, plus four sign points of [0:a:b:a+b].
    # Thus on both orientations a nonconstant quartet necessarily contains zero.
    ex[I] = ex[rev(I)] = cert

zero4 = {I for I in sym if all(square(i) for i in I)} | ex.keys()
empty4 = sym.keys()-zero4
ban4 = empty4|zero4
print("proved quotient obstructions (oriented):",
      len(empty4),"empty;",len(zero4),"nonconstant solutions require zero")
print("additional nonsymmetric zero-only quartets",sorted(ex))

P = {(0,*s) for s in combinations(range(1,19),4) if gcd(*s)==1}
exceptions = {canon(J) for J in [(0,1,2,6,10),(0,3,5,6,10),(0,2,4,5,11),
                                  (0,2,5,7,11),(0,1,5,8,11),(0,1,6,8,11)]}
table12 = [(24,1),(120,1),(8,1),(24,25),(120,49),(40,1),(168,1)]
certified, why = {}, {}
for I in sorted(P):
    subs = {normal(J)[2] for J in combinations(I,4)}
    if subs & ban4:
        L = ()
        reason = "quartet forces empty or zero among the hits"
    elif I[-1] <= 9:
        L = tuple(Fraction(q,a) for q,a in table12[:2] if all(square(a+q*j) for j in I))
        reason = "Table 2, N=10"
    elif canon(I)==canon((0,1,2,9,11)):
        L = ()
        reason = "explicit empty list in section 7"
    elif I[-1]<=11 and canon(I) not in exceptions:
        # Only the six classes in the section 7 footnote are left undetermined
        # at N=11,12. Do not treat Table 2 as exhaustive for those classes.
        L = tuple(Fraction(q,a) for q,a in table12 if all(square(a+q*j) for j in I))
        reason = "Table 2, N=12 outside six exceptions"
    else:
        continue
    assert all(0<r.numerator<=cut for r in L)
    certified[I] = L
    why[I] = reason

def ncopies(I):
    return sum(57-d*I[-1] for d in range(1,56//I[-1]+1))

print("oriented and reflection classes enumerated:",len(P),len({canon(I) for I in P}))
print("five positive-hit exclusions by source:",Counter(why.values()))
print("five nonempty lists:",[(I,tuple(map(str,L))) for I,L in certified.items() if L])
print("five classes and copies excluded:",len(certified),sum(map(ncopies,certified)))
print("four classes and copies excluded:",len(ban4),sum(map(ncopies,ban4)))

short = [(J,*normal(J)) for J in combinations(S,5) if normal(J)[2][-1]<=18]
assert len(S)==13 and S[0]==0 and max(S)<=56
assert not {normal(J)[2] for J in combinations(S,4)} & ban4
assert not {I for J,t,d,I in short} & certified.keys()
for J,t,d,I in short:
    print("survives",J,"offset",t,"dilation",d,"oriented",I)

# Verify the benchmark and what the one known first-pattern slope does
# on the entire putative 13-hit certificate.
hits = tuple(j for j in range(57) if square(1+24*j))
print("benchmark",hits,"on S",tuple(j for j in S if j in hits))
q0,a0 = 1560236590459536,711405345985489
hits0 = tuple(j for j in range(57) if square(a0+q0*j))
assert q0>cut and gcd(q0,a0)==1
print("first independent quartet witness:",hits0,tuple(isqrt(a0+q0*j) for j in hits0))
```
