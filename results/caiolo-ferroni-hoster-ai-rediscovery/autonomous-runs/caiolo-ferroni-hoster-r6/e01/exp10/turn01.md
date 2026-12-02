```python
from math import comb
from fractions import Fraction
from itertools import product

# W[T][k] is the coefficient of f(T) in gamma_k (Theorem 4.9).
W = [[0]*4 for _ in range(64)]
for S in range(32):
    if S & (S << 1):
        continue
    Q = 63 ^ S
    for T in range(64):
        if T & Q == T:
            W[T][S.bit_count()] += (-1)**(Q.bit_count()-T.bit_count())

def terminal(rank, lower):
    bit = 1 << (rank-1)
    f = {bit: 1}
    for mult, subflags in lower:
        for mask, n in subflags.items():
            f[mask | bit] = f.get(mask | bit, 0) + mult*n
    return f

def weighted(flags):
    return tuple(sum(n*W[T][k] for T,n in flags.items()) for k in range(4))

B = [None]
for r in range(1,7):
    B.append(terminal(r, [(comb(r,k), B[k]) for k in range(1,r)]))
BW = [None] + [weighted(f) for f in B[1:]]
pairs = [(i,n) for i in range(7) for n in range(7-i)]
triples = sorted((i+2*j+h,i,j,h) for i in range(7)
                 for j in range(4) for h in range(7) if i+2*j+h <= 6)

def deck(u,v):
    # P[a,b,c] is the flag table ending at one p-containing flat:
    # a full lines, b full planes, c individual points in other planes.
    P = {}
    w = comb(v,2)
    for r,a,b,c in triples:
        if r == 6:
            break
        lower = []
        for i in range(a+1):
            for j in range(b+1):
                for h in range(b-j+1):
                    for z in range(c+1):
                        s = i+2*j+h+z
                        n = comb(a,i)*comb(b,j)*comb(b-j,h)*comb(c,z)*v**h
                        if s:
                            lower.append((n*u**i*w**j, B[s]))
                        if s < r:
                            lower.append((n, P[i,j,h+z]))
        P[a,b,c] = terminal(r+1,lower)

    # Tables in the binomial basis binom(a,i)*binom(b,n).
    D = {key:[0]*4 for key in pairs}
    D[0,0] = W[0].copy()
    for r,i,j,h in triples:
        n = j+h
        m = comb(n,j)*v**h
        for mult,vec in ([(m*u**i*w**j, BW[r])] if r else []) + (
                [(m,weighted(P[i,j,h]))] if r<6 else []):
            for k in range(4):
                D[i,n][k] += mult*vec[k]
    return D

def discriminant(g):
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def chow(g):
    return [sum(g[k]*comb(6-2*k,m-k) for k in range(4) if 0<=m-k<=6-2*k)
            for m in range(7)]

def evaluate(D,a,b):
    g = [0]*4
    for (i,n),vec in D.items():
        w = comb(a,i)*comb(b,n)
        for k in range(4):
            g[k] += w*vec[k]
    return tuple(g)

def absent_six(a,b,u,v):
    return sum(comb(a,i)*comb(b,j+h)*comb(j+h,j)*u**i*comb(v,2)**j*v**h
               for r,i,j,h in triples if r==6)

A = [1,2,3,4,5,6,8,16,64,1000,10**6]
U = [2,3,4,5,8,16,64,1000,10**6]
V = [3,4,5,6,8,16,64,1000,10**6]
tested = 0
best = None
for u,v in product(U,V):
    D = deck(u,v)
    for a,b in product(A,A):
        if a+2*b<7:
            continue
        g = evaluate(D,a,b)
        assert g[0] == absent_six(a,b,u,v)
        disc = discriminant(g)
        tested += 1
        if disc < 0:
            print("COUNTEREXAMPLE (a,b,u,v), gamma, H ascending, discriminant:",
                  (a,b,u,v),g,chow(g),disc)
            raise SystemExit
        assert min(g)>0
        score = Fraction(disc,(g[1]*g[2])**2)
        if best is None or score<best[0]:
            best = (score,(a,b,u,v),g,disc)
        if (a,b,u,v)==(1,3,2,3):
            print("anchor (1,3,2,3):",g,chow(g),disc)
print("grid count, minimum normalized discriminant and witness:",tested,best)

# Each flag uses at most six distinct pages. Point-choice weights have
# total degree <=6 in (u,v): before a page fills, at most d-1 individual
# choices occur there; choosing the full remainder has multiplicity one.
# Thus these mixed forward differences give the exact polynomial, not a fit.
samples = {(s,t):deck(2+s,3+t) for s,t in pairs}
C = {}
for i,n in pairs:
    for s,t in pairs:
        C[i,n,s,t] = tuple(
            sum((-1)**(s+t-l-m)*comb(s,l)*comb(t,m)*samples[l,m][i,n][k]
                for l in range(s+1) for m in range(t+1))
            for k in range(4))

# Cover a+2b>=7 by three orthants. Translate the page-count basis
# exactly by Vandermonde and seek opposite signs at fixed negative inputs.
nodes = list(dict.fromkeys([Fraction(1),Fraction(1,16),Fraction(1,2),
                            Fraction(1,8),Fraction(2),Fraction(1,4)] +
                           [Fraction(n,d) for d in [1,2,4,8,16,32,64,128]
                            for n in range(1,33)]))
for a0,b0 in [(1,3),(3,2),(5,1)]:
    rows = {}
    for p,q in pairs:
        for s,t in pairs:
            row = tuple(sum(comb(a0,i-p)*comb(b0,n-q)*C[i,n,s,t][k]
                            for i,n in pairs if i>=p and n>=q)
                        for k in range(4))
            if any(row):
                rows[p,q,s,t] = row
    base = rows[0,0,0,0]
    assert base == evaluate(samples[0,0],a0,b0)
    print("orthant", (a0,b0), "nonzero rows",len(rows),
          "min gamma0,gamma3 coefficients",
          min(g[0] for g in rows.values()),min(g[3] for g in rows.values()))
    def signed(z,sgn,g):
        p,q = z.numerator,z.denominator
        return sgn*(g[0]*q**3-g[1]*p*q*q+g[2]*p*p*q-g[3]*p**3)
    good = {}
    for sgn in (1,-1):
        good[sgn] = [z for z in nodes if signed(z,sgn,base)>0 and
                     all(signed(z,sgn,g)>=0 for g in rows.values())]
    witness = next(((x,y) for x in good[1] for y in good[-1] if x>y),None)
    if witness:
        for z,sgn in zip(witness,(1,-1)):
            vals = [signed(z,sgn,g) for g in rows.values()]
            print("  at", -z, "sign",sgn,"min signed cleared coefficient",
                  min(vals),"strict rows",sum(v>0 for v in vals),
                  "signed cleared constant",signed(z,sgn,base))
    else:
        print("  no common separator pair; good counts",
              len(good[1]),len(good[-1]))
```
