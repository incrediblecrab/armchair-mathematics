```python
from itertools import combinations
from functools import cache
from fractions import Fraction as Q
from math import comb, factorial

T = {(i, j) for i in range(1, 17) for j in range(i, 17)}
def le(x, y):
    return x[0] <= y[0] and x[1] <= y[1]

def rank(k):
    return tuple(sorted(x for x in T if sum(x) == k))

def sparse(R):
    return [(R[0], a, b, R[-1]) for a, b in combinations(R[1:-1], 2)]

def parts(D):
    return tuple(k for i in range(1, 17) if (k := sum(x == i for x, y in D)))

def shape(A, B):
    outer = {x for x in T if any(le(x, y) for y in B)}
    P = {x for x in outer if any(le(y, x) for y in A)}
    minima = {(i,j) for i,j in P if (i-1,j) not in P and (i,j-1) not in P}
    maxima = {(i,j) for i,j in P if (i+1,j) not in P and (i,j+1) not in P}
    if minima != set(A) or maxima != set(B):
        return None
    seen = {min(P)}
    todo = list(seen)
    while todo:
        i,j = todo.pop()
        for x in ((i-1,j),(i+1,j),(i,j-1),(i,j+1)):
            if x in P and x not in seen:
                seen.add(x)
                todo.append(x)
    return (P, parts(outer), parts(outer-P)) if seen == P else None

def paths(dx, dy):
    return comb(dx+dy, dx) if min(dx,dy) >= 0 else 0

def pf(M):
    n, sign, prev = len(M), 1, 1
    for k in range(0,n,2):
        a = next((j for j in range(k+1,n) if M[k][j]), None)
        if a is None:
            return 0
        if a != k+1:
            M[a], M[k+1] = M[k+1], M[a]
            for row in M:
                row[a], row[k+1] = row[k+1], row[a]
            sign = -sign
        p = M[k][k+1]
        if k+2 == n:
            return sign*p
        for i in range(k+2,n):
            for j in range(i+1,n):
                v = p*M[i][j] - M[k][i]*M[k+1][j] + M[k][j]*M[k+1][i]
                M[i][j], rem = divmod(v, prev)
                assert rem == 0
                M[j][i] = -M[i][j]
        prev = p
    return 1

@cache
def free_block(lam, r, t):
    n = len(lam)
    odd = (n-r) % 2
    G = [[0]*(n+odd) for _ in range(n+odd)]
    pref = [0]*n
    # In a free row the first east step records its diagonal entry.
    # After it, the path starts at (1,y); distinct y's are taken in order.
    for y in range(r+1,t+n):
        w = [paths(a-1,t+j-y) for j,a in enumerate(lam)]
        for i in range(n):
            for j in range(i+1,n):
                G[i][j] += pref[i]*w[j] - pref[j]*w[i]
        pref = [a+b for a,b in zip(pref,w)]
    if odd:
        for i in range(n):
            G[i][n] = pref[i]
    for i in range(len(G)):
        for j in range(i):
            G[i][j] = -G[j][i]
    return G

def omega(lam, mu, t):
    r = len(mu)
    G = free_block(lam,r,t)
    # Fixed sources (mu_i,i); all sinks (lambda_j,t-1+j), one-based.
    F = [[paths(a-u,t-1+j-i) for j,a in enumerate(lam)]
         + [0]*(len(G)-len(lam)) for i,u in enumerate(mu)]
    M = [[0]*r + row for row in F]
    M += [[-F[i][j] for i in range(r)] + row for j,row in enumerate(G)]
    return (-1)**(r*(r-1)//2)*pf(M)

@cache
def kernel(m,h,j):
    k = m-h-2*j
    # Expand (1-2x)^k=((1-x)-x)^k, then integrate each beta monomial.
    return sum(Q((-1)**v*comb(k,v), m*comb(m-1,j+v)) for v in range(k+1))

@cache
def scaled_binomials(m):
    # Row k is m! times the monomial coefficient vector of binom(t,k).
    f, rows = [1], []
    for k in range(m+1):
        scale = factorial(m)//factorial(k)
        rows.append([scale*a for a in f])
        f = [a-k*b for a,b in zip([0]+f, f+[0])]
    return rows

def analyze(A,B,b):
    obj = shape(A,B)
    if obj is None:
        return None
    P,lam,mu = obj
    m,h = len(P),b-15
    s = m-h
    vals = [omega(lam,mu,t) for t in range(1,s+2)]
    assert vals[0] == 1
    H = [sum((-1)**k*comb(m+1,k)*vals[d-k] for k in range(d+1))
         for d in range(s+1)]
    assert H == H[::-1]
    rem, gamma = H.copy(), []
    for j in range(s//2+1):
        g = rem[j]
        gamma.append(g)
        for k in range(s-2*j+1):
            rem[j+k] -= g*comb(s-2*j,k)
    assert not any(rem) and min(gamma) >= 0
    K = [kernel(m,h,j) for j in range(len(gamma))]
    assert min(K) > 0
    terms = [g*k for g,k in zip(gamma,K)]
    E,O = sum(terms[::2]),sum(terms[1::2])
    L = E-O
    # A surjective k-label filling cuts a linear extension into k blocks;
    # every descent is a mandatory cut.
    c = [0]+[sum(H[d]*comb(m-1-d,k-1-d) for d in range(min(s,k-1)+1))
             for k in range(1,m+1)]
    coeff = [0]*(m+1)
    for count,row in zip(c,scaled_binomials(m)):
        for d,a in enumerate(row):
            coeff[d] += count*a
    assert coeff[0] == 0 and Q(coeff[1],factorial(m)) == L
    return dict(A=A,B=B,P=P,lam=lam,mu=mu,m=m,h=h,ratio=O/E,E=E,O=O,L=L,
                c=c,first=vals[:3],coeff=coeff)

def verify_by_strict_chains(R):
    cells = sorted(R["P"])
    ind = {x:i for i,x in enumerate(cells)}
    masks = [0]
    for k,(i,j) in enumerate(cells):
        pred = sum(1<<ind[x] for x in ((i-1,j),(i,j-1)) if x in ind)
        masks += [u|(1<<k) for u in masks if u&pred == pred]
    ix = {u:i for i,u in enumerate(masks)}
    edges = []
    for k in range(len(cells)):
        bit = 1<<k
        edges.append([(ix[u^bit],v) for v,u in enumerate(masks)
                      if u&bit and (u^bit) in ix])
    v = [0]*len(ix)
    v[ix[0]] = 1
    top = ix[(1<<len(cells))-1]
    counts = [0]
    for k in range(1,len(cells)+1):
        w = v.copy()
        for layer in edges:
            for a,b in layer:
                w[b] += w[a]
        v = [a-b for a,b in zip(w,v)]
        counts.append(v[top])
    assert counts == R["c"]
    L = sum(Q((-1)**(k-1)*counts[k],k) for k in range(1,len(counts)))
    assert L == R["L"] and len(ix) == R["first"][1]
    return len(ix)

def show(label,R):
    print(label, "A rows",tuple(i for i,j in R["A"]),
          "B rows",tuple(i for i,j in R["B"]), "lambda",R["lam"],"mu",R["mu"])
    print("m,h",R["m"],R["h"],"Omega(1..3)",R["first"],"O/E",R["ratio"],
          "1-O/E approx",format(float(1-R["ratio"]),".6e"))
    print("E",R["E"],"O",R["O"],"L",R["L"],
          "strict-chain verified; ideals",verify_by_strict_chains(R),flush=True)

for b in (22,24):
    RA,RB = rank(16),rank(b)
    rows = [R for A in sparse(RA) for B in sparse(RB)
            if (R := analyze(A,B,b)) is not None]
    control = analyze(RA,RB,b)
    best = max(rows,key=lambda R:R["ratio"])
    print("b",b,"attempted",len(sparse(RA))*len(sparse(RB)),"retained",len(rows),
          "O>E",sum(R["O"]>R["E"] for R in rows),
          "ties for max",sum(R["ratio"]==best["ratio"] for R in rows),
          "above control",sum(R["ratio"]>control["ratio"] for R in rows),
          "min L",min(R["L"] for R in rows))
    for label,group in (("sparse",rows),("control",[control])):
        cc = [a for R in group for a in R["coeff"][1:]]
        print(label,"positive/zero/negative coefficients",
              sum(a>0 for a in cc),sum(a==0 for a in cc),sum(a<0 for a in cc))
    show("sparse maximum",best)
    show("full band",control)
    for R in rows+[control]:
        if min(R["coeff"]) < 0:
            verify_by_strict_chains(R)
            print("COUNTEREXAMPLE",R["lam"],R["mu"],"negative coefficients",
                  [(d,str(Q(a,factorial(R["m"])))) for d,a in enumerate(R["coeff"]) if a<0],
                  "strict counts c_0..c_m",R["c"],flush=True)
```
