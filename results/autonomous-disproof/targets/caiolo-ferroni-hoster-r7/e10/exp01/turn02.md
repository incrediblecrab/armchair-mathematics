```python
from functools import cache
from itertools import combinations_with_replacement, accumulate
from collections import defaultdict, Counter
from math import comb, prod
from time import monotonic

# The smallest quadratic margins were at the largest sampled field order.
# Test whether any field order can produce a failure in ranks 5 through 8.
tops = [(c,*e) for c in range(2,13)
        for e in combinations_with_replacement(range(4),3)]
def rank(t):
    return 2*t[0]+sum(t[1:])

def finish(rows,r,aug):
    n = r+int(aug)
    diff = [0]*(n+1)
    for k in range(r):
        width = n-k
        s = (-1)**(r-k+1)
        for j,v in enumerate(rows[k]):
            diff[j] += s*v
            diff[j+width] -= s*v
    return tuple(accumulate(diff[:-1]))

def gam(h):
    d = len(h)-1
    assert h == h[::-1]
    g = []
    for i in range(d//2+1):
        g.append(h[i]-sum(a*comb(d-2*j,i-j) for j,a in enumerate(g)))
    return tuple(g)

def engine(q):
    @cache
    def G(n,k):
        if not 0 <= k <= n: return 0
        if k == 0 or k == n: return 1
        return G(n-1,k-1)+q**k*G(n-1,k)
    @cache
    def gl(h):
        return prod(q**h-q**i for i in range(h))
    @cache
    def triple(n,a,b,z):
        return (G(n,a)*G(n-a,b)*q**(a*b)*
                sum(G(a,h)*G(b,h)*gl(h)*G(n-a-b,z-h)*q**((a+b-h)*(z-h))
                    for h in range(max(0,z-(n-a-b)),min(a,b,z)+1)))
    @cache
    def traces(c,cap):
        ret = []
        for l in range(min(c,cap//2)+1):
            n,room = c-l,cap-2*l
            for a in range(min(n,room)+1):
                for b in range(min(n-a,room-a)+1):
                    for z in range(min(n-max(a,b),room-a-b)+1):
                        v = G(c,l)*triple(n,*sorted((a,b,z)))
                        if v: ret.append((l,n,a,b,z,room-a-b-z,v))
        return ret
    @cache
    def lift(e,d):
        return tuple(G(e,j)*q**(d*j) for j in range(e+1))
    @cache
    def canon(l,a,b,z):
        return (l,*sorted((a,b,z)))
    def rows(top,cap):
        out = defaultdict(int)
        c,A,B,C = top
        for l,n,a,b,z,left,v in traces(c,cap):
            p,s,u = lift(A,n-a),lift(B,n-b),lift(C,n-z)
            for i in range(min(A,left)+1):
                vi = v*p[i]
                for j in range(min(B,left-i)+1):
                    vij = vi*s[j]
                    for k in range(min(C,left-i-j)+1):
                        out[canon(l,a+i,b+j,z+k)] += vij*u[k]
        ans = [[0]*(k+1) for k in range(cap+1)]
        for t,w in out.items():
            row = ans[rank(t)]
            for j,f in enumerate(F(t)):
                row[j] += w*f
        return ans
    @cache
    def F(t):
        k = rank(t)
        return finish(rows(t,k-1),k,True) if k else (1,)
    return rows

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d

def newton(values):
    coeff = []
    while values:
        coeff.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    while coeff and coeff[-1] == 0:
        coeff.pop()
    return coeff

def degree_bound(top,r):
    # All coefficients are polynomials in q by the Gaussian count.
    # Each complete proper flag can be encoded by r-1 ordered points.
    # Thus all flag counts, and their fixed linear combinations gamma_i,
    # are O(q^((r-1)*(max(dim V_i)-1))) along prime powers.
    return (r-1)*(top[0]+top[-1]-1)

pairs = [(top,r) for top in tops for r in range(5,min(8,rank(top))+1)]
samples = {key:[] for key in pairs}
bound = max(degree_bound(*key) for key in pairs)
start = monotonic()
for q in range(2,2+bound+3):
    rows = engine(q)
    for top in tops:
        ranks = [r for r in range(5,min(8,rank(top))+1)
                 if q <= 2+degree_bound(top,r)+2]
        if ranks:
            vals = rows(top,max(ranks)-1)
            for r in ranks:
                g = gam(finish(vals,r,False))
                samples[top,r].append(g)
                if q == 2 and top == (4,0,0,0) and r == 8:
                    assert g == (274432,10624016,46455496,26952558)
print("gamma samples collected",len(pairs),round(monotonic()-start,2),flush=True)

counts = Counter()
negatives = []
for (top,r),gs in samples.items():
    B = degree_bound(top,r)
    coef = [newton(list(col)) for col in zip(*gs)]
    assert max(map(len,coef)) <= B+1
    # Degree of the discriminant: homogeneous of degree 2m-2 in gamma.
    m = (r-1)//2
    D = (2*m-2)*max(len(col)-1 for col in coef)
    state = [col[:] for col in coef]
    ds = []
    for i in range(D+3):
        g = tuple(col[0] for col in state)
        if i < len(gs): assert g == gs[i]
        ds.append(disc(g))
        for col in state:
            for j in range(len(col)-1):
                col[j] += col[j+1]
    dc = newton(ds)
    assert len(dc) <= D+1
    for name,col in [('discriminant',dc)]+[('gamma'+str(i),v) for i,v in enumerate(coef)]:
        shift = 2
        while not (col[0] > 0 and min(col) >= 0) and shift < 40:
            if col[0] <= 0:
                break
            for j in range(len(col)-1): col[j] += col[j+1]
            shift += 1
        if col[0] > 0 and min(col) >= 0:
            counts[r,name,shift] += 1
        else:
            negatives.append((top,r,name,shift,col[0]>0,min(col)>=0))
print("all-integer-order Newton certificates by (rank,quantity,base order)",sorted(counts.items()))
print("uncertified",len(negatives),negatives[:20],"seconds",round(monotonic()-start,2))
```
