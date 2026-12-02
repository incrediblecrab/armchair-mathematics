```python
from collections import defaultdict
from functools import cache
from math import prod
from sympy import Poly, cyclotomic_poly, factorint, primerange, symbols

def quartic_masks(k):
    M, N = 1 << k, 2*k
    y = 0
    for j in range(1, k):
        b = 1 << j
        y, = [v for v in (y, y+b) if (2*v*v-3*v+2) % (2*b) == 0]
    def mul(g, h):
        a,b = g
        c,d = h
        return ((a*c+y*b*d) % M, (a*d+b*c) % M)
    def inv(g):
        a,b = g
        s = pow(a*a-y*b*b, -1, M)
        return (a*s % M, -b*s % M)
    P = [(1,0)]
    for j in range(N):
        P.append(mul(P[-1], (0,1)))
    assert P[N] == (0,0)
    W = [(1-u, -v) for u,v in P]
    Wi = [None] + [inv(w) for w in W[1:]]
    tab = defaultdict(list)
    tab[1,0].append(("tail",))
    for L in range(1,N):
        ps = list(map(int,primerange(2,(N-1)//L+1)))
        def visit(j,ds,v,qs):
            if j == len(ps):
                tab[v].append((L, qs, 1))
                tab[inv(v)].append((L, qs, -1))
                return
            p = ps[j]
            if L % p:
                visit(j+1,ds,v,qs)
            news = [(d*p,-s) for d,s in ds if L*d*p<N]
            u = v
            for d,s in news:
                u = mul(u,(W if s==1 else Wi)[d*L])
            visit(j+1,ds+news,u,qs+(p,))
        visit(0,[(1,1)],mul(W[L],(1,0)),())
    pairs = []
    for r, labels in tab.items():
        s = tuple(-u % M for u in r)
        if r <= s and s in tab:
            pairs.append((r,labels,s,tab[s]))
    print("quartic k,y,cases,size,ALL opposite residue labels:",
          k,y,sum(map(len,tab.values())),len(tab),pairs,flush=True)
    return pairs

for k in (8,24):
    pairs = quartic_masks(k)
    mask8 = () if k==8 else (2,)
    assert {frozenset((i,j)) for _,I,_,J in pairs for i in I for j in J} == {
        frozenset(((2,(2,5),s),(8,mask8,-s))) for s in (-1,1)}

# k=24 survivors: n=20*A, m=16*B with A,B squarefree,
# primes of A > 23, primes of B > 5, mu(A)=mu(B).
# Test all equal-totient survivors with both indices <= 20000.
limit = 20000
def cores(base, lower):
    for c in range(1,limit//base+1):
        fac = factorint(c)
        if all(int(p)>lower and e==1 for p,e in fac.items()):
            ps = tuple(map(int,fac))
            yield c, ps, (prod(p-1 for p in ps),len(ps)%2)

# Work exactly in Z[w]/(w^2-3*w+4), where w=2*x^2 at a quartic root.
one = (1,0)
def mul(g,h):
    a,b = g
    c,d = h
    return (a*c-4*b*d, a*d+b*c+3*b*d)

@cache
def wp(e):
    if e==0:
        return one
    u = wp(e//2)
    v = mul(u,u)
    return mul(v,(0,1)) if e%2 else v

@cache
def scaled_base(base,d):
    # 2^(4d) * Phi_base(x^d) at x^2=w/2.
    coeff = (1,-1,1,-1,1) if base==20 else (1,0,0,0,1)
    return tuple(sum((h*wp(j*d)[i]) << ((4-j)*d)
                     for j,h in enumerate(coeff) if h) for i in (0,1))

@cache
def scaled_phi(base,ps):
    # Returns num/den = 2^(4*phi(core)) * Phi_(base*core)(x).
    ds = [(1,1)]
    for p in ps:
        ds = [(d,-s) for d,s in ds] + [(p*d,s) for d,s in ds]
    num = den = one
    for d,s in ds:
        if s==1:
            num = mul(num,scaled_base(base,d))
        else:
            den = mul(den,scaled_base(base,d))
    assert den != (0,0)
    return num,den

right = defaultdict(list)
for B,qs,key in cores(16,5):
    right[key].append((B,qs))
tested = unequal = 0
hits = []
unequal_examples = []
for A,ps,key in cores(20,23):
    for B,qs in right[key]:
        tested += 1
        if A!=B:
            unequal += 1
            if len(unequal_examples)<5:
                unequal_examples.append((20*A,16*B))
        u,v = scaled_phi(20,ps)
        r,s = scaled_phi(16,qs)
        h = mul(u,s)
        j = mul(r,v)
        if h == (-j[0],-j[1]):
            hits.append((20*A,16*B))
print("bounded exact test: pairs, unequal cores, unequal examples, divisibilities:",
      tested,unequal,unequal_examples,hits)
x = symbols("x")
D = Poly(2*x**4-3*x**2+2,x)
for n,m in hits:
    F = Poly(cyclotomic_poly(n,x)+cyclotomic_poly(m,x),x)
    const,fac = F.factor_list()
    print("hit",n,m,"factorization",const,
          [(str(g.as_expr()),e,g.is_cyclotomic) for g,e in fac],
          "quartic irreducible",D.is_irreducible)

# The first nonconstant terms control the remaining unbounded cases
# after cancelling Phi_20(x)^mu(A) against -Phi_16(x)^mu(B) at D.
for base in (20,16):
    H = Poly(cyclotomic_poly(base,x)-1,x)
    e,c = min((mon[0],v) for mon,v in H.terms())
    print("base, first exponent and coefficient after constant:",base,e,c)
print("Phi20+Phi16 divided by D:",divmod(
    Poly(cyclotomic_poly(20,x)+cyclotomic_poly(16,x),x),D))
```
