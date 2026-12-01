```python
from functools import lru_cache
from math import comb, factorial
from sympy import Poly, Rational, symbols, primerange

t = symbols("t")
ranks = range(13, 25)

def solve(d, counts, upper):
    p = [0]*d + [(-1)**d]
    for k in range(d):
        a = upper[k]
        width = d-k+1
        scale = (-1)**(d-k+1)*counts[k]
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
    d = len(p)-1
    out = []
    for i in range(d//2+1):
        a = p[i]
        out.append(a)
        for j in range(d-2*i+1):
            p[i+j] -= a*comb(d-2*i,j)
    assert not any(p)
    return out

@lru_cache(None)
def endpoints(q):
    G, proj, out = [[1]], [[1]], {}
    pw = [q**i for i in range(2*max(ranks)+1)]
    for r in range(1,max(ranks)+1):
        row = G[-1]
        G.append([1]+[row[k-1]+pw[k]*row[k] for k in range(1,r)]+[1])
        if r in ranks:
            row = G[r-2]+[0]
            a = [pw[2*k]*row[k] for k in range(1,r)]
            b = [pw[k-1]*row[k-1] for k in range(1,r)]
            out[r] = [gamma(solve(r,[1]+[v+h*w for v,w in zip(a,b)],proj))
                      for h in (2,q+1)]
        if r < max(ranks):
            proj.append(solve(r,G[r],proj))
    return out

def path(n):
    return [comb(n+1-i,i) for i in range((n+1)//2+1)]

def intervals(g):
    p = Poly.from_list([a*(-1)**i for i,a in enumerate(g)][::-1],t)
    iv = p.intervals(eps=Rational(1,2**24))
    assert len(iv) == len(g)-1 and all(k==1 for _,k in iv)
    return [ab for ab,k in iv]

def tail_start(vals,C,leading):
    dif = []
    while vals:
        dif.append(vals[0])
        vals = [b-a for a,b in zip(vals,vals[1:])]
    # Starting upper bound C+m; check the sharper degree and leading term.
    assert not any(dif[C+1:]) and dif[C] == factorial(C)*leading
    while dif and dif[-1] == 0:
        dif.pop()
    assert dif and dif[-1] > 0
    q = 2
    while dif[0] <= 0 or min(dif) < 0:
        for i in range(len(dif)-1):
            dif[i] += dif[i+1]
        q += 1
        if q > 4096:
            return None
    # Positive constant and nonnegative forward differences at q:
    # strict positivity at all integers q+s by the Newton formula.
    return q

def common_sign_test(L,R,q):
    m = len(L)-1
    def controls(g):
        return [v*(-q)**i*factorial(i)*factorial(m-i) for i,v in enumerate(g)]
    def split(c):
        left,right = [],[]
        while c:
            left.append(c[0] << (len(c)-1))
            right.append(c[-1] << (len(c)-1))
            c = [a+b for a,b in zip(c,c[1:])]
        return left,right[::-1]
    def variations(c):
        s = [a>0 for a in c if a]
        return sum(a!=b for a,b in zip(s,s[1:]))
    signs = []
    def record(a,b):
        if a and b and (a>0)==(b>0):
            if not signs or signs[-1] != (a>0):
                signs.append(a>0)
    def visit(a,b,d):
        record(a[0],b[0])
        if d<22 and variations(a)+variations(b)>1:
            al,ar = split(a)
            bl,br = split(b)
            visit(al,bl,d+1)
            visit(ar,br,d+1)
        record(a[-1],b[-1])
    visit(controls(L),controls(R),0)
    return len(signs)==m+1

for r in ranks:
    m, C = (r-1)//2, comb(r,2)
    # Predicted coefficientwise q->infinity limits of q^-C gamma(q*z):
    # z times the independence polynomial of a path, and a longer path.
    limits = [[0]+path(r-4), path(r-2)]
    il,ir = map(intervals,limits)
    probes = [(0,1)]
    for j in range(1,m):
        a = max(il[j-1][1],ir[j-1][1])
        b = min(il[j][0],ir[j][0])
        assert a < b
        probes.append((int(a.p+b.p),int(a.q+b.q)))
    probes.append((1,0))
    weights = [[(-1)**j*(-a)**i*b**(m-i) for i in range(m+1)]
               for j,(a,b) in enumerate(probes)]
    cols = [[[] for _ in probes] for _ in limits]
    for q in range(2,C+m+3):
        for edge,g in enumerate(endpoints(q)[r]):
            scaled = [c*q**i for i,c in enumerate(g)]
            for col,w in zip(cols[edge],weights):
                col.append(sum(a*b for a,b in zip(w,scaled)))
    tails = [tail_start(col,C,sum(a*b for a,b in zip(w,lim)))
             for edge,lim in zip(cols,limits) for col,w in zip(edge,weights)]
    if None in tails:
        print("r",r,"limit confirmed; tail search cap reached",flush=True)
        continue
    Q = max(tails)
    stop = min(Q,1025)
    misses = [q for q in primerange(2,stop)
              if not common_sign_test(*endpoints(q)[r],q)]
    print("r",r,"both scaled path limits confirmed exactly;",
          "fixed rational probes certify every integer q >=",Q,
          "; primes below",stop,"with missing certificate",misses,
          "; all primes and all h certified:",stop==Q and not misses,flush=True)
```
