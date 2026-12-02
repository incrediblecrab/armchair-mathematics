```python
from functools import cache
from itertools import product
from math import comb, factorial, gcd, prod
from collections import Counter
from time import monotonic

N = 60
BITS = 512
X = 1 << BITS
fac = [factorial(i) for i in range(N + 1)]
choose = [[comb(n, j) for j in range(n + 1)] for n in range(N + 1)]
start = monotonic()

# In subset convolution, the loopless indicator with rank weight a^rk
# is exp(-L) exp(L+aB), with L,B the loop/nonloop singleton letters.
# On loopless matroids its convolution selects flats. Substitution into
# (1-x)(kappa-xI)^(-1) cancels exp(-L) on the left and gives D^(-1)E,
# D=(exp(L-B)-x exp(L-xB))/(1-x), E=exp(L-xB).
# word() is n! times its coefficient for one ordered rank word, at x=X.
@cache
def word(n, zeros):
    if n == 0:
        return 1
    r = n - zeros.bit_count()
    acc = 0
    suff = zeros
    prefix_rank = 0
    for i in range(1, n + 1):
        prefix_rank += 1 - (suff & 1)
        suff >>= 1
        v = choose[n][i] * word(n-i, suff)
        term = (v << (BITS * (prefix_rank + 1))) - v
        acc += -term if prefix_rank & 1 else term
    q, rem = divmod(acc, X-1)
    assert rem == 0
    return ((-1 if r & 1 else 1) << (BITS*r)) - q

def profiles(n):
    for k in range(4, min(12, n//3) + 1):
        for a in range(1, k):
            b = k-a
            for s in range(3, (n-b)//k + 1):
                t, r = divmod(n-a*s, b)
                if r == 0 and t > s:
                    yield ((s,a),(t,b))
            for b in range(1, k-a):
                c = k-a-b
                for s in range(3, (n-b-2*c)//k + 1):
                    for t in range(s+1, (n-a*s-c)//(b+c) + 1):
                        u, r = divmod(n-a*s-b*t, c)
                        if r == 0 and u > t:
                            yield ((s,a),(t,b),(u,c))

def gamma(h, n):
    h, rem = divmod(h, fac[n])
    assert rem == 0
    L = n-5
    coeff = []
    for _ in range(L+1):
        v = h % X
        if v >= X//2:
            v -= X
        coeff.append(v)
        h = (h-v) >> BITS
    assert h == 0 and coeff == coeff[::-1]
    g = []
    for j in range(L//2+1):
        g.append(coeff[j]-sum(a*choose[L-2*i][j-i] for i,a in enumerate(g)))
    return tuple(g)

def model(n, ps):
    # A saturated primal flag point < line < plane has sizes 1,l,p.
    # u,v are the positions of the third and fourth greedy rank gains.
    # Complementing the reversed primal word gives the dual rank word.
    @cache
    def inner(u,p):
        vmask = (3 << (n-2)) | (1 << (n-u))
        total = 0
        for v in range(u+1, p+2):
            weight = fac[p-u]//fac[p+1-v] * fac[n-v]
            total += weight*word(n, vmask | (1 << (n-v)))
        return total

    @cache
    def W(l,p):
        return ((l-1)*(p-l)*(n-p) *
                sum((fac[l-2]//fac[l+1-u])*inner(u,p) for u in range(3,l+2)))

    sizes = {s for P in ps for s,a in P}
    pairs = {(s,t) for P in ps for s,a in P for t,b in P
             if s<t or (s==t and a>=2)}
    w = W(2,3)
    bundle = {s:W(s,s+1)+2*W(2,s+1) for s in sizes}
    U = gamma(6*comb(n,3)*w,n)
    lines = {s:gamma(s*(n-s)*bundle[s]
                     - 6*(comb(s,2)*(n-s)+comb(s,3))*w,n) for s in sizes}
    edges = {(s,t):gamma(s*W(s,s+t)+t*W(t,s+t)+2*s*t*W(2,s+t)
                          - s*t*(bundle[s]+bundle[t]),n) for s,t in pairs}
    inner.cache_clear()
    W.cache_clear()
    return U,lines,edges

def edgecounts(P):
    return tuple(((s,t), comb(a,2) if s==t else a*b)
                 for s,a in P for t,b in P if s<t or (s==t and a>=2))

def value(g,t):
    if t is None:
        return (-1)**(len(g)-1)*g[-1]
    a,h = t
    if not a:
        return g[0]
    v = g[-1]
    for j,c in enumerate(reversed(g[:-1]),1):
        v = -a*v + (c << (h*j))
    return v

def probes(g):
    d = len(g)-1
    for bits in (3,5,7):
        runs = []
        last = 1
        for e in range(-72,15):
            for m in range(1<<bits, 2<<bits):
                a,h = m << max(0,e-bits), max(0,bits-e)
                while h and not a&1:
                    a >>= 1
                    h -= 1
                t = a,h
                v = value(g,t)
                if not v:
                    continue
                sign = 1 if v>0 else -1
                if sign != last:
                    runs.append([])
                    last = sign
                if runs:
                    runs[-1].append(t)
        if len(runs)==d:
            return [[(0,0)]] + runs[:-1] + [[None]]
    raise ArithmeticError(("uniform separators",d))

def priority(ts):
    # Try the logarithmic midpoint first, then the quartiles.
    queue = [(0,len(ts))]
    for lo,hi in queue:
        if lo < hi:
            m = (lo+hi)//2
            yield ts[m]
            queue.extend(((lo,m),(m+1,hi)))

def inversion(sizes, graph):
    # Independent inversion on individual dual flats, grouped only by
    # permutations internal to a leg. A flat's complement is cyclic.
    def rank(T):
        n = sum(T)
        return min(4,n,*(2+n-a for a in T),
                   *(3+n-T[i]-T[j] for i,j in graph))
    cyclic = []
    for T in product(*(range(s+1) for s in sizes)):
        r = rank(T)
        if all(not a or rank(T[:i]+(a-1,)+T[i+1:])==r for i,a in enumerate(T)):
            cyclic.append(T)
    cyclic.sort(key=sum)
    q = {T:sum(T)-rank(T) for T in cyclic}
    H = {}
    for T in cyclic:
        if sum(T)==0:
            H[T]=1
            continue
        mu = {T:1}
        total = 0
        for C in reversed(cyclic):
            if C==T or not all(c<=t for c,t in zip(C,T)):
                continue
            d = q[T]-q[C]
            num = 0
            sm = 0
            for Y,my in mu.items():
                if all(c<=y for c,y in zip(C,Y)):
                    mult = prod(comb(t-c,y-c) for t,c,y in zip(T,C,Y))
                    sm += mult*my
                    num += (mult*my) << (BITS*(q[T]-q[Y]))
            mu[C] = -sm
            num -= sm << (BITS*d)
            reduced,rem = divmod(num,X-1)
            assert not rem
            total += ((-1)**d * prod(comb(t,c) for t,c in zip(T,C))
                      * reduced * H[C])
        H[T] = total
    flats = sum(prod(comb(s,c) for s,c in zip(sizes,C)) for C in cyclic)
    return flats,H[sizes]

tot = graph_tot = checks = rescued = 0
failures = []
for n in range(13,N+1):
    ps = sorted(profiles(n))
    if not ps:
        continue
    assert len(set(ps))==len(ps)
    U,ls,es = model(n,ps)
    rows = [(P,edgecounts(P)) for P in ps]
    d = len(U)-1
    nr_tests = len(rows)*(d+1)
    checks += nr_tests
    tot += len(rows)
    graph_tot += sum(1 << comb(sum(a for _,a in P),2) for P in ps)
    maxtries = 0
    sample = []
    for j,ts in enumerate(probes(U)):
        eps = (-1)**j
        todo = rows
        for it,t in enumerate(priority(ts),1):
            u = eps*value(U,t)
            l = {s:eps*value(g,t) for s,g in ls.items()}
            e = {p:min(0,eps*value(g,t)) for p,g in es.items()}
            bad = []
            minval = None
            for P,C in todo:
                worst = u+sum(a*l[s] for s,a in P)+sum(m*e[p] for p,m in C)
                if minval is None or worst<minval:
                    minval = worst
                if worst<=0:
                    bad.append((P,C))
            if it==1 and n in (13,15):
                sample.append((t,minval))
            if it==1:
                rescued += len(bad)
            todo = bad
            if not todo:
                break
        maxtries = max(maxtries,it)
        failures.extend((n,j,P) for P,C in todo)
    if n==15:
        sizes = (3,3,4,5)
        graph = ((0,1),(0,3),(1,2),(2,3))
        cc = Counter(tuple(sorted((sizes[i],sizes[j]))) for i,j in graph)
        actual = tuple(U[j]+sum(ls[s][j] for s in sizes)
                       +sum(m*es[p][j] for p,m in cc.items()) for j in range(d+1))
        flats,h = inversion(sizes,graph)
        assert h == sum(a*(X**j)*(1+X)**(n-5-2*j) for j,a in enumerate(actual))
        print("twisted inversion:",sizes,graph,"flats",flats,"gamma",actual,flush=True)
    if sample:
        print("sample (t=(a,h) means a/2^h; signed minima scaled by 2^(h*d)):",
              n,sample,flush=True)
    print("n profiles max_grid_tries cumulative_unresolved seconds",
          n,len(rows),maxtries,len(failures),round(monotonic()-start,1),flush=True)

print("TOTAL profiles, profile/labeled-graph pairs, endpoint/interior signs, "
      "first-probe misses:",tot,graph_tot,checks,rescued)
print("unresolved:",len(failures),failures[:25])
```
