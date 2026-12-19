```python
from math import comb, factorial, prod

# Fill exactly the gaps below the infinite-tail cutoffs from run 2.
cut = {11:(111,82), 12:(137,101), 13:(166,121),
       14:(197,144), 15:(231,168), 16:(268,195)}
R = max(cut)
cases = [(r,e,g,r*(r-1)+e+g) for r in cut for e in (0,1)
         for g in range(2,cut[r][e])]
N = max(2*r-2+e+g for r,e,g,D in cases)
maxD = max(D for r,e,g,D in cases)
facts = [factorial(i) for i in range(maxD//2+1)]
binom = [[comb(n,j) for j in range(n//2+1)] for n in range(maxD+1)]

# Homogeneous symmetric coordinates s=a+b, p=ab, z=p/s^2.
# Pairing h with n+1-h gives m_n=s^n Q_n(z).
def Q(n,z):
    return ((n+1)//2 if n%2 else 1)*prod(
        h*(n+1-h)+(n+1-2*h)**2*z for h in range(1,n//2+1))

def det(M):
    prev = sign = 1
    for j in range(len(M)-1):
        v = next((v for v in range(j,len(M)) if M[v][j]),None)
        if v is None:
            return 0
        if v != j:
            sign = -sign
            M[v],M[j] = M[j],M[v]
        p = M[j][j]
        for i in range(j+1,len(M)):
            x = M[i][j]
            for k in range(j+1,len(M)):
                M[i][k] = (p*M[i][k]-x*M[j][k])//prev
        prev = p
    return sign*M[-1][-1]

def cofactors(m):
    A = [[m[i+j] for j in range(R-1)]+[int(i==j) for j in range(R+1)]
         for i in range(R+1)]
    prev = 1
    co = {}
    for p in range(R-1):
        pivot = A[p][p]
        if not pivot:
            for r in cut:
                for e in (0,1):
                    I = [*range(r-1),r-1+e]
                    co[r,e] = [(-1)**(v+r-1)*det(
                        [[m[u+j] for j in range(r-1)] for u in I if u!=i])
                        for v,i in enumerate(I)]
            return co
        for row in A[p+1:]:
            x = row[p]
            for j in range(p+1,2*R):
                row[j] = (pivot*row[j]-x*A[p][j])//prev
        prev = pivot
        r = p+2
        if r in cut:
            for e in (0,1):
                s = r-1+e
                co[r,e] = [A[s][R-1+i] for i in [*range(r-1),s]]
    return co

def column_sum(m,co,r,e,g):
    v = r-1+g
    c = co[r,e]
    return sum(c[i]*m[v+i] for i in range(r-1))+c[-1]*m[v+r-1+e]

def interpolate(v):
    newton = []
    while v:
        a, rem = divmod(v[0],facts[len(newton)])
        assert rem == 0
        newton.append(a)
        v = [y-x for x,y in zip(v,v[1:])]
    p = [newton[-1]]
    for j in range(len(newton)-2,-1,-1):
        p = [newton[j]-j*p[0]]+[x-j*y for x,y in zip(p,p[1:])]+[p[-1]]
    return p

samples = [[] for _ in cases]
for z in range(maxD//2+1):
    m = [Q(n,z) for n in range(N+1)]
    co = cofactors(m)
    for (r,e,g,D),v in zip(cases,samples):
        if 2*z <= D:
            v.append(column_sum(m,co,r,e,g))

# Independent specialization of (8.4) to a=b=1 for every minor.
ones = [(n+1)**n for n in range(N+1)]
ones_co = cofactors(ones)
stats = {r:[0,0,0,0] for r in cut}
for (r,e,g,D),v in zip(cases,samples):
    p = interpolate(v)
    assert sum(x << (D-2*j) for j,x in enumerate(p)) == column_sum(ones,ones_co,r,e,g)
    s = stats[r]
    s[0] += 1
    s[1] += D+1
    if min(p) < 0:
        s[2] += 1
    if min(p) < 0 or p[0] <= 0:
        # Ordinary coefficient [a^(D-k)b^k], not a gamma-basis coefficient.
        for k in range(D//2+1):
            c = sum(p[j]*binom[D-2*j][k-j] for j in range(k+1))
            if c < 0:
                print("NEGATIVE",r,e,g,"I",[*range(r-1),r-1+e],
                      "J",[*range(r-1),r-1+g],"a,b exponents",D-k,k,"c",c,flush=True)
                raise SystemExit
            s[3] += (1 if 2*k==D else 2)*int(c==0)
    # Otherwise p[0]*(a+b)^D already gives strict positivity in every degree.
print("r : minors, ordinary coefficients, minors with negative gamma coefficient, ordinary zeros")
for r,s in stats.items():
    print(r,*s)
print("totals",*[sum(s[i] for s in stats.values()) for i in range(4)])
```
