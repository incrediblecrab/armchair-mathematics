```python
from itertools import combinations, product
from math import gcd
from sympy import primerange, primitive_root

def orbit_counter(p, k, a, b):
    # Inputs to count() are discrete logs of seed slopes; n denotes field zero.
    n = p - 1
    A, B = k*(a-1), k*(b-1)
    dx, dy = gcd(n, A), gcd(n, B)
    t = n // dx
    v = pow(A//dx, -1, t) if t > 1 else 0
    d = gcd(n, t*B)
    def key(x, y):
        if x == n:
            return n*p + (n if y == n else y % dy)
        j = -(x//dx)*v  # reduce the first log to x mod dx
        return (x % dx)*p + (n if y == n else (y + j*B) % d)
    def weight(q):
        x, y = divmod(q, p)
        return n // gcd(n, A if x != n else 0, B if y != n else 0)
    if k == 3 and p <= 19:
        tab = [[key(x, y) for y in range(p)] for x in range(p)]
        weights = [weight(q) for q in range(p*p)]
        def count(X, Y):
            return sum(weights[q] for q in {tab[x][y] for x, y in zip(X, Y)})
    else:
        def count(X, Y):
            return sum(map(weight, set(map(key, X, Y))))
    return count

def field(p):
    g = int(primitive_root(p))
    log = [p-1]*p
    for j in range(p-1):
        log[pow(g, j, p)] = j
    inv = [0] + [pow(x, -1, p) for x in range(1, p)]
    return g, log, inv

def seeds(p, f, reps, log, inv):
    # y runs through all r*s, including zero, excluding s.
    return tuple(log[(f[y]-f[s])*inv[(y-s) % p] % p]
                 for s in reps for y in range(p) if y != s)

def direct(p, f, z, inv):
    return {((f[y]-f[x])*inv[y-x] % p, (z[y]-z[x])*inv[y-x] % p)
            for x, y in combinations(range(p), 2)}

def witness(p, F, Z):
    # F[x], Z[x] are the two heights divided by x for x != 0.
    for i in range(2, p):
        u, v = (F[i]-F[1]) % p, (Z[i]-Z[1]) % p
        if u or v:
            for j in range(i+1, p):
                det = i*j*(u*(Z[j]-Z[1])-v*(F[j]-F[1])) % p
                if det:
                    return (0, 1, i, j, det)
            break
    return None

def hit(p, f, z, inv, params, w, nd):
    dirs = direct(p, f, z, inv)
    assert len(dirs) == nd and w[-1] % p
    print("COUNTEREXAMPLE", p, params, "det witness", w,
          "points", [(x,f[x],z[x]) for x in range(p)],
          "normalized directions (1,u,v)", sorted(dirs), flush=True)
    raise SystemExit

uniform_n = special_n = 0
uniform_rows, special_rows, k6_rows = [], [], []
for p in map(int, primerange(5, 1202)):
    n = p-1
    ks = [k for k in range(6,n+1,3) if n % k == 0]
    special = {(1+n//k, 1+3*(n//k)): k for k in ks}
    if p > 151 and not special:
        continue
    g, log, inv = field(p)
    exps = range(2,p) if p <= 151 else sorted({e for pair in special for e in pair})
    f = {a: [pow(x,a,p) for x in range(p)] for a in exps}
    S = {a: seeds(p, f[a], (1,), log, inv) for a in exps}
    best = nonlinear = best_special = None
    for a,b in (combinations(exps,2) if p <= 151 else special):
        ga, gb = f[a][g], f[b][g]
        det = (ga-g)*(gb-g)*(gb-ga) % p  # rows at x=1,g,g^2, origin as base
        assert det
        nd = orbit_counter(p,1,a,b)(S[a],S[b])
        if nd <= p:
            hit(p,f[a],f[b],inv,("uniform",a,b),(0,1,g,g*g%p,det),nd)
        row = (nd,a,b,det)
        if p <= 151:
            uniform_n += 1
            if best is None or row < best:
                best = row
            if n//gcd(n,a-1,b-1) > 3 and (nonlinear is None or row < nonlinear):
                nonlinear = row
        if (a,b) in special:
            special_n += 1
            k = special[a,b]
            item = (nd,k,a,b,det)
            if best_special is None or item < best_special:
                best_special = item
            if k == 6 and (p <= 100 or p in (193,601,1201)):
                k6_rows.append((p,nd,det))
    if best:
        nd,a,b,_ = best
        assert len(direct(p,f[a],f[b],inv)) == nd
        uniform_rows.append((p,best,nonlinear))
    if best_special:
        special_rows.append((p,best_special))
print("Uniform: graphs, primes =", uniform_n,len(uniform_rows))
print("Per prime: (p,min D,min D excluding <=3 origin rays) =",
      [(p,r[0],s[0] if s else None) for p,r,s in uniform_rows])
print("Closest uniform excluding <=3 rays (gap above p,p,(D,a,b,det)) =",
      min((s[0]-p,p,s) for p,r,s in uniform_rows if s))
print("Special family: graphs, primes =",special_n,len(special_rows))
print("Closest special (gap above p,p,(D,k,a,b,det)) =",
      min((r[0]-p,p,r) for p,r in special_rows))
print("k=6 samples (p,D,det) =",k6_rows,flush=True)

for p in (7,13,19):
    n, h = p-1,(p-1)//3
    g, log, inv = field(p)
    reps = (1,g,g*g%p)
    coeffs = [(1,i,j) for i,j in product(range(p),repeat=2)]
    coeffs += [(0,1,j) for j in range(p)] + [(0,0,1)]
    heights = []
    for a in range(1,h+1):
        power = [pow(x,a,p) for x in range(p)]
        for c in coeffs:
            f = [0]+[power[x]*c[log[x]%3] % p for x in range(1,p)]
            F = [f[x]*inv[x] % p for x in range(p)]
            mono = c[0]==1 and pow(c[1],3,p)==1 and c[2]==c[1]**2%p
            heights.append((a,c,f,F,seeds(p,f,reps,log,inv),mono))
    rules = {(a,b):orbit_counter(p,3,a,b) for a in range(1,h+1)
             for b in range(a,h+1)}
    best = None
    tested = planar = 0
    for U,V in combinations(heights,2):
        a,c,f,F,X,m = U
        b,e,z,Z,Y,l = V
        if (a == b == 1) or (m and l):
            continue  # exclude piecewise-linear pairs and pairs already uniform
        w = witness(p,F,Z)
        if w is None:
            planar += 1
            continue
        nd = rules[a,b](X,Y)
        tested += 1
        if nd <= p:
            hit(p,f,z,inv,("switch",g,a,b,c,e),w,nd)
        if best is None or nd < best[0]:
            best = (nd,g,a,b,c,e,w)
            bf,bz = f,z
    dirs = sorted(direct(p,bf,bz,inv))
    assert len(dirs) == best[0]
    print("Cubic switches: p,nonplanar,planar,min(D,g,a,b,c,d,witness) =",
          p,tested,planar,best,flush=True)
    if p == 7:
        print("p=7 minimizing switch: normalized directions (1,u,v) =",dirs)
```
