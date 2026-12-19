```python
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, factorial

cols = tuple(range(8))
pairs = tuple(combinations(cols, 2))
rules = []
for r in range(4):
    rules.append([
        (J, [(j, J[:p] + J[p+1:], (-1)**(r+p)) for p, j in enumerate(J)])
        for J in combinations(cols, r+1)
    ])
splits = [(J, tuple(j for j in cols if j not in J), (-1)**(sum(J)-6))
          for J in combinations(cols, 4)]

def paths(dx, dy):
    return comb(dx + dy, dx) if dx >= 0 and dy >= 0 else 0

def pair_terms(lam, mu, t):
    minors = {(): 1}
    for r, expansion in enumerate(rules):
        row = [paths(lam[j]-mu[r], t+j-(r+1)) for j in cols]
        minors = {J: sum(sign * row[j] * minors[K] for j, K, sign in terms)
                  for J, terms in expansion}

    prefix = [0]*8
    Q = {ij: 0 for ij in pairs}
    for y in range(5, t+8):
        h = [paths(lam[j]-1, t+j-y) for j in cols]
        for i, j in pairs:
            Q[i,j] += prefix[i]*h[j] - prefix[j]*h[i]
        prefix = [p+x for p, x in zip(prefix, h)]

    adjacent = crossing = nested = 0
    for J, (a,b,c,d), sign in splits:
        m = sign * minors[J]
        adjacent += m * Q[a,b] * Q[c,d]
        crossing -= m * Q[a,c] * Q[b,d]
        nested   += m * Q[a,d] * Q[b,c]
    return adjacent, crossing, nested

def sublevel_count(lam, mu, t):
    # A row state records the extended row lengths at each of the t-1 cuts.
    dp = {(lam[0]+1,)*(t-1): 1}
    for hi, lo in zip(lam, mu+(0,)*4):
        dp = {s: sum(count for prev, count in dp.items()
                     if all(x == 0 or x < y for x,y in zip(s, prev)))
              for s in combinations_with_replacement(range(lo, hi+1), t-1)}
    return sum(dp.values())

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return out

def slope(C):
    return sum(Fraction((-1)**(j-1)*C[j], j) for j in range(1, len(C)))

def scaled_monomials(C):
    n = len(C)-1
    den = factorial(n)
    out = [0]*(n+1)
    falling = [1]
    for k, ck in enumerate(C):
        m = ck * (den // factorial(k))
        for i, x in enumerate(falling):
            out[i] += m*x
        falling = [a-k*b for a,b in zip([0]+falling, falling+[0])]
    return out

records = []
print("w c v | cells | Omega(2),Omega(3) | adjacent,crossing,nested | other two | total slope | positive coefficients/degrees")
for w in (22,26):
    for c in (2,4,6):
        lam = (w,w-2,w-5,w-7,c+3,c+2,c+1,c)
        for v in (c-1,c+2):
            mu = (v+9,v+6,v+3,v)
            n = sum(lam)-sum(mu)
            samples = [pair_terms(lam,mu,t) for t in range(n+2)]
            total = list(map(sum,samples))
            assert total[:4] == [0,1,sublevel_count(lam,mu,2),sublevel_count(lam,mu,3)], (lam,mu,total[:4])
            components = [differences(list(y)) for y in zip(*samples)]
            assert all(D[-1] == 0 for D in components), (lam,mu,"pair degree check")
            A,X,N = (slope(D[:-1]) for D in components)
            C = differences(total)[:-1]
            coeff = scaled_monomials(C)
            S = A+X+N
            assert coeff[0] == 0 and S == Fraction(coeff[1],factorial(n)) == slope(C)
            positive = sum(x>0 for x in coeff[1:])
            print(w,c,v,"|",n,"|",total[2:4],"|",str(A),str(X),str(N),"|",str(A+N),"|",str(S),"|",f"{positive}/{n}",flush=True)
            if any(x<0 for x in coeff):
                print("CANDIDATE",lam,mu,"negative coefficients",
                      [(i,str(Fraction(x,factorial(n)))) for i,x in enumerate(coeff) if x<0],
                      "proper-chain vector",C[1:],flush=True)
            margin = abs(S)/(abs(X)+abs(A+N)) if abs(X)+abs(A+N) else None
            records.append((S,margin,(w,c,v),positive,n))
print("Minimum slope:", min((s,p) for s,m,p,k,n in records))
print("Smallest relative crossing-vs-rest margin:", min((m,p) for s,m,p,k,n in records if m is not None))
print("Positive nonconstant coefficients:", sum(k for s,m,p,k,n in records), "of",sum(n for s,m,p,k,n in records))
```
