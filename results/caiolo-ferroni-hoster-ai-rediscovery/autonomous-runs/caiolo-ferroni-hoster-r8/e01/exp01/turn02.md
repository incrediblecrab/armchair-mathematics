```python
from math import comb, factorial
from sympy import primerange

def solve(d, counts, upper):
    p = [0]*d + [(-1)**d]
    for k, n in enumerate(counts[:d]):
        a = upper[k]
        width = d-k+1
        scale = (-1)**(d-k+1)*n
        window = 0
        for j in range(len(a)+width-1):
            if j < len(a):
                window += a[j]
            if j >= width:
                window -= a[j-width]
            p[j] += scale*window
    assert p.pop() == 0 and p == p[::-1]
    return p

def gamma(p):
    p = p[:]
    n = len(p)-1
    g = []
    for j in range(n//2+1):
        a = p[j]
        g.append(a)
        for k in range(n-2*j+1):
            p[j+k] -= a*comb(n-2*j, k)
    assert not any(p)
    return g

def controls(g, q):
    # Bernstein controls of (1-y)^m gamma(-qy/(1-y)), scaled by m!.
    m = len(g)-1
    return [a*(-q)**i*factorial(i)*factorial(m-i) for i,a in enumerate(g)]

def split(c):
    m = len(c)-1
    l, r = [], []
    while c:
        shift = len(c)-1
        l.append(c[0] << shift)
        r.append(c[-1] << shift)
        c = [a+b for a,b in zip(c,c[1:])]
    return l, r[::-1]

def signs(c):
    s = [1 if a>0 else -1 for a in c if a]
    return s[0], s[-1], sum(a!=b for a,b in zip(s,s[1:]))

def joint_certificate(g, h, q):
    # Record common signs in increasing order of y. A nonzero first/last
    # Bernstein control after ignoring zeros gives the one-sided sign.
    # m alternations certify every positive combination of the two endpoints.
    seq = []
    deepest = 0
    def add(a,b):
        if a==b and (not seq or seq[-1]!=a):
            seq.append(a)
    def visit(a,b,depth):
        nonlocal deepest
        deepest = max(deepest,depth)
        l1,r1,v1 = signs(a)
        l2,r2,v2 = signs(b)
        add(l1,l2)
        if depth<36 and (max(v1,v2)>1 or (v1==v2==1 and l1!=l2)):
            al,ar = split(a)
            bl,br = split(b)
            visit(al,bl,depth+1)
            visit(ar,br,depth+1)
        add(r1,r2)
    visit(controls(g,q),controls(h,q),0)
    return len(seq)-1, deepest

def search(q, R):
    pw = [q**i for i in range(2*R+1)]
    G = [[1]]
    for d in range(1,R+1):
        prev = G[-1]
        G.append([1]+[prev[k-1]+pw[k]*prev[k] for k in range(1,d)]+[1])
    proj = [[1]]
    misses = []
    worst = (0,0)
    for r in range(1,R+1):
        if r>=5:
            row = G[r-2]
            left = [1]
            right = [1]
            for k in range(1,r):
                a = pw[2*k]*row[k] if k<len(row) else 0
                b = pw[k-1]*row[k-1]
                left.append(a+2*b)
                right.append(a+(q+1)*b)
            g = gamma(solve(r,left,proj))
            h = gamma(solve(r,right,proj))
            assert min(g+h)>0
            alt, dep = joint_certificate(g,h,q)
            worst = max(worst,(dep,r))
            if alt != len(g)-1:
                misses.append((r,alt,len(g)-1))
        proj.append(solve(r,G[r],proj))
    return misses,worst

primes = list(primerange(2,101)) + [1009,65537]
R = 52
total = 0
failed = []
for q in primes:
    misses,worst = search(q,R)
    total += R-4-len(misses)
    if misses:
        failed.append((q,misses))
    print("q",q,"ranks certified",R-4-len(misses),"deepest subdivision (depth,rank)",worst,
          "uncertified",misses,flush=True)
print("certified (rank,prime) pairs",total,"of",len(primes)*(R-4),
      "; each covers all h in [2,q+1]; unresolved",failed)
```
