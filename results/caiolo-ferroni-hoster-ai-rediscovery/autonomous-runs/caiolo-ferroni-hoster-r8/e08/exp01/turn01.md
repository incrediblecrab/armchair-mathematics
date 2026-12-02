```python
from collections import Counter
from itertools import accumulate, combinations
from math import comb, factorial
import sympy as sp

q, x, z = sp.symbols("q x z")
pairs = [3 << (2*i) for i in range(4)]
nonbases = {a | b for a, b in combinations(pairs, 2)} - {pairs[2] | pairs[3]}
rn = [min(4, B.bit_count()) - int(B in nonbases) for B in range(256)]

# Swaps within each pair, and exchanges of pairs 0,1 or 2,3, preserve V8.
def orbit(B):
    v = [(B & p).bit_count() for p in pairs]
    return tuple(sorted(v[:2]) + sorted(v[2:]))

rep = {}
canon = [rep.setdefault(orbit(B), B) for B in range(256)]
reps = sorted(set(canon))
upper = {B: Counter(canon[C] for C in range(256) if C & B == B) for B in reps}

# Evaluate at a radix large enough to recover the exact polynomial in q.
# A projected flag has Gaussian degree <= binom(9,2)=36. At q=1 its
# multiplicities count coordinate flags inside a Boolean lattice on 17 elements.
# For m strict steps there are <= (m+1)^17 choices, and the x-coefficient
# norm of the product of B-kernel entries is <= 2^13. This bounds the
# absolute coefficient sum before cancellation by 14*14^17*2^13.
K = 1 << 128
assert 2 * 14**18 * 2**13 < K
G = [[1]]
for n in range(1, 10):
    G.append([1] + [G[n-1][k-1] + K**k * G[n-1][k] for k in range(1,n)] + [1])

def unpack(v):
    out = []
    for _ in range(37):
        c = (v + K//2) % K - K//2
        out.append(c)
        v = (v-c)//K
    assert v == 0
    return out

def gamma_family(j):
    def rank(a, B):
        return a + rn[B] + min(9-a, B.bit_count()-rn[B], j)
    def flat(a, B):
        r = rank(a,B)
        return (a == 9 or rank(a+1,B) > r) and all(
            rank(a,B | (1 << i)) > r for i in range(8) if not B & (1 << i))
    ranks = {(a,B): rank(a,B) for a in range(10) for B in reps if flat(a,B)}
    H = {}
    for (a,B), r in sorted(ranks.items(), key=lambda item: -item[1]):
        c = 13-r
        if not c:
            assert (a,B) == (9,255)
            H[a,B] = [1]
            continue
        # Solve BH*=R, multiplying the row by (1-x) to handle geometric sums.
        delta = [0]*(c+2)
        delta[c], delta[c+1] = (-1)**c, -(-1)**c
        for b in range(a,10):
            for C, mult in upper[B].items():
                s = ranks.get((b,C))
                if s is None or (a,B) == (b,C):
                    continue
                d = s-r
                assert d > 0
                w = (-1)**(d+1) * mult * G[9-a][b-a]
                for i, h in enumerate(H[b,C]):
                    v = w*h
                    delta[i] += v
                    delta[i+d+1] -= v
        row = list(accumulate(delta))
        assert row[-2:] == [0,0]
        H[a,B] = row[:-2]
        assert H[a,B] == H[a,B][::-1]
    h = [unpack(v) for v in H[0,0]]
    gamma = []
    for i in range(7):
        gamma.append([h[i][k] - sum(comb(12-2*t,i-t)*gamma[t][k] for t in range(i))
                      for k in range(37)])
    for i in range(13):
        assert h[i] == [sum(comb(12-2*t,i-t)*gamma[t][k]
                             for t in range(min(i,12-i)+1)) for k in range(37)]
    labeled = [sum(flat(a,B) for B in range(256)) for a in range(10)]
    return gamma, labeled, len(ranks)

def ev(p, n):
    v = 0
    for a in reversed(p):
        v = v*n+a
    return v

def variations(seq):
    s = [1 if v > 0 else -1 for v in seq if v]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm_H(g, field):
    gs = [ev(p,field) for p in g]
    h = [sum(comb(12-2*t,i-t)*gs[t] for t in range(min(i,12-i)+1))
         for i in range(13)]
    P = sp.Poly.from_list(h[::-1], x, domain=sp.QQ)
    zeros = 0
    while P.TC() == 0:
        P = P.exquo(sp.Poly(x,x,domain=sp.QQ))
        zeros += 1
    F = P.sqf_part()
    chain = F.sturm()
    vm = variations([f.LC()*(-1)**f.degree() for f in chain])
    v0 = variations([f.TC() for f in chain])
    return (zeros,F.degree(),vm,v0), h

def interpolate_integer_polynomial(values, start):
    # Newton forward interpolation at consecutive integers.
    dif = list(values)
    coeff = []
    for i in range(len(values)):
        a, rem = divmod(dif[0], factorial(i))
        assert rem == 0
        coeff.append(a)
        dif = [v-u for u,v in zip(dif,dif[1:])]
    while len(coeff)>1 and not coeff[-1]:
        coeff.pop()
    p = [coeff[-1]]
    for i in reversed(range(len(coeff)-1)):
        k = start+i
        p = [coeff[i]-k*p[0]] + [a-k*b for a,b in zip(p,p[1:])] + [p[-1]]
    return p

def disc_at(g, n):
    cs = [ev(p,n) for p in g]
    P = sp.Poly.from_list(cs[::-1],z,domain=sp.ZZ)
    d = len(cs)-1
    if P.degree() == d:
        return int(P.discriminant())
    if P.degree() == d-1:
        return int(P.LC()**2 * P.discriminant())
    return 0

def positive_events(cs):
    p = sp.Poly.from_list(cs[::-1],q,domain=sp.ZZ)
    assert not p.is_zero
    valuation = min(m[0] for m,_ in p.terms())
    p = p.exquo(sp.Poly(q**valuation,q)).primitive()[1]
    def var(f):
        return variations(f.all_coeffs())
    def reverse(f):
        return sp.Poly.from_list(f.all_coeffs()[::-1],q,domain=sp.ZZ)
    # Descartes on (0,1), (1,2), (2,infinity); use exact isolation only
    # where Descartes has not already excluded every root.
    events = []
    for a in (0,1):
        f = p.shift(a)
        if var(reverse(f).shift(1)):
            events.extend((l,r) for (l,r),m in p.intervals(
                inf=a, sup=a+1, eps=sp.Rational(1,64)) if r>0)
        if p.eval(a+1) == 0:
            events.append((a+1,a+1))
    if var(p.shift(2)):
        events.extend((l,r) for (l,r),m in p.intervals(
            inf=2, eps=sp.Rational(1,64)))
    return (valuation,p.degree(),sorted(set(events)))

for j in (1,2,3,4,0):
    g, counts, norbits = gamma_family(j)
    print("j",j,"flat masks by a",counts,"orbit types",norbits,flush=True)
    print("Gamma(2,z) ascending", [ev(p,2) for p in g])
    print("[q^36]Gamma ascending", [p[36] for p in g])
    for n in (2,3,5):
        triple, h = sturm_H(g,n)
        print("q",n,"(zero mult,sqf degree,V(-inf),V(0))",triple)
        if triple[2]-triple[3] < triple[1]:
            print("COUNTEREXAMPLE j,q,H ascending",j,n,h,flush=True)
    v = min(k for p in g for k,a in enumerate(p) if a)
    reduced = [p[v:] for p in g]
    D = max(k for p in reduced for k,a in enumerate(p) if a)
    bound = (2*(len(reduced)-1)-2)*D
    vals = [disc_at(reduced,n) for n in range(1,bound+2)]
    disc = interpolate_integer_polynomial(vals,1)
    assert ev(disc,bound+2) == disc_at(reduced,bound+2)
    print("removed q power",v,"coefficient degree",D,flush=True)
    events = []
    for name,p in (("constant",reduced[0]),("leading",reduced[-1]),("discriminant",disc)):
        val, deg, roots = positive_events(p)
        print(name,"q-valuation",val,"remaining degree",deg,"positive isolators",roots,flush=True)
        events.extend(roots)
    # Test every prime power up through the last critical interval and the
    # first prime beyond it. This includes any prime-power boundary itself.
    last = max([2] + [int(sp.ceiling(r)) for l,r in events])
    fields = [n for n in range(2,last+1) if len(sp.factorint(n)) == 1]
    fields.append(int(sp.nextprime(last)))
    for n in fields:
        cert,h = sturm_H(g,n)
        print("region/boundary test",j,n,cert)
        if cert[2]-cert[3] < cert[1]:
            print("COUNTEREXAMPLE j,q,H ascending",j,n,h)
    print("finished j",j,flush=True)
```
