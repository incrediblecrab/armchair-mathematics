```python
from math import factorial

# Close the first uncertified column, k=20. Together with columns 1..19
# this would prove the full d=21 inequality for unbounded m and n.
K = 20
cols = (17, 18, 19, 20)
fac = [factorial(i) for i in range(K*K//2+2)]

def det_int(a):
    sign, old = 1, 1
    for j in range(len(a)-1):
        if not a[j][j]:
            t = next((i for i in range(j+1,len(a)) if a[i][j]),None)
            if t is None:
                return 0
            a[j],a[t] = a[t],a[j]
            sign = -sign
        p = a[j][j]
        for i in range(j+1,len(a)):
            for h in range(j+1,len(a)):
                a[i][h] = (p*a[i][h]-a[i][j]*a[j][h])//old
        old = p
    return sign*a[-1][-1]

def toeplitz(y,z):
    e = [1,z]
    for j in range(1,K-1):
        e.append(e[j-1]-j*y*e[j])
    prev,cur = [1]*K,e
    out = [1,1]
    for r in range(1,K):
        nxt = []
        for d in range(K-r):
            if prev[d]:
                v = (cur[d]**2-cur[abs(d-1)]*cur[d+1])//prev[d]
            else:
                v = det_int([[e[abs(d+i-j)] for j in range(r+1)]
                             for i in range(r+1)])
            nxt.append(v)
        out.append(nxt[0])
        prev,cur = cur,nxt
    return out

def interpolate(vals,start):
    a,coef = list(vals),[]
    while a:
        q,r = divmod(a[0],fac[len(coef)])
        assert not r
        coef.append(q)
        a = [v-u for u,v in zip(a,a[1:])]
    p = [coef[-1]]
    for j in range(len(coef)-2,-1,-1):
        b = start+j
        p = [coef[j]-b*p[0]]+[p[i-1]-b*p[i] for i in range(1,len(p))]+[p[-1]]
    return p

# Recover Gessel's determinant as I_0^k times a polynomial in
# y=1/x, z=I_1/I_0; degree bounds are floor(k^2/2) in y and k in z.
grid = {k:[] for k in cols}
for y in range(1,K*K//2+2):
    vals = [toeplitz(y,z) for z in range(2,K+3)]
    for k in cols:
        if y<=k*k//2+1:
            grid[k].append(interpolate([v[k] for v in vals[:k+1]],2))
terms = {}
spot = toeplitz(-3,23)
for k in cols:
    by_l = [interpolate([u[l] for u in grid[k]],1) for l in range(k+1)]
    assert sum(c*(-3)**p*23**l for l,u in enumerate(by_l)
               for p,c in enumerate(u))==spot[k]
    pm = max(p for u in by_l for p,c in enumerate(u) if c)
    terms[k] = [[(l,u[p]) for l,u in enumerate(by_l) if u[p]] for p in range(pm+1)]

def moments(k):
    # Streaming evaluation: only pm+1 consecutive Bessel-product rows are live.
    t = terms[k]
    width = len(t)
    h = [None]*width
    h[0] = [1]+[0]*k
    r,s,central = 0,0,1
    while True:
        while r<2*s+width-1:
            v = h[r%width]
            r += 1
            q = [0]*(k+1)
            for l in range(r%2,k+1,2):
                q[l] = (2*r*(l*v[l-1]+((k-l)*v[l+1] if l<k else 0)))//(r+l)
            h[r%width] = q
        num,den = 0,central
        for p,items in enumerate(t):
            if p:
                num *= 2*s+p
                den *= 2*s+p
            u = h[(2*s+p)%width]
            num += sum(c*u[l] for l,c in items)
        out,rem = divmod(num,den)
        assert not rem
        yield out
        central = central*(4*s+2)//(s+1)
        s += 1

# J is a moment sequence with nonnegative weight (X-Y)^2/2, so its
# consecutive ratios are nondecreasing. Both anchor tests propagate:
# F_k(s)F_{k-1}(s) grows by at most ell per step. Expanding the minor
# of A_k=F_k-F_{k-1} then gives J(A_k)>=J(F_k)-C*F_k*F_{k-1}>0.
ell,C = K*K*(K-1)**2,K**4+(K-1)**4
p,f = [],[]
gp,gf = moments(K-1),moments(K)
u = None
quad = 17*K*(K-1)
for s in range(quad+4):
    p.append(next(gp))
    f.append(next(gf))
    if s<2*K+5:
        continue
    t = s-3
    j0 = f[t]*f[t+2]-f[t+1]**2
    j1 = f[t+1]*f[t+3]-f[t+2]**2
    if j0>C*f[t]*p[t] and j1>ell*j0:
        u = t
        print("First propagating moment anchor tested from s=42:",u,
              "; floors of 10^6 times J/(C*F20*F19), J_next/(ell*J):",
              10**6*j0//(C*f[t]*p[t]),10**6*j1//(ell*j0))
        break
if u is None:
    u = quad
    print("Using the proved quadratic log-convexity threshold:",u)
a20 = [x-y for x,y in zip(f,p)]
assert a20[K]==1 and a20[K+1]==K*K
minor = [a20[s]*a20[s+2]-a20[s+1]**2 for s in range(K,u)]
last_not_pos = max((K+i for i,z in enumerate(minor) if z<=0),default=K-1)
print("A20 log-convexity finite remainder (+,0,-):",
      sum(z>0 for z in minor),minor.count(0),sum(z<0 for z in minor),
      "; strict for every s >=",last_not_pos+1)
assert last_not_pos<2*K+2

# R19(s)<=361 for s>=42 by the previously certified log-convexity and
# exponential bound. Once L20>361, R20>=L20>361 persists by monotonicity
# of R20. Thus A19/A20 strictly decreases, L20 strictly increases,
# and both R20>R19 and L20>L19 hold forever.
g17,g18 = moments(17),moments(18)
a18,a19 = [],[]
t = None
for s in range(len(a20)-1):
    f17,f18 = next(g17),next(g18)
    a18.append(f18-f17)
    a19.append(p[s]-f18)
    if s>=2*K+2 and a20[s+1]-a19[s]>(K-1)**2*a20[s]:
        t = s
        break
assert t is not None
assert a20[K+1]-a19[K]==2*K-1
print("First separation anchor tested from s=42:",t,
      "; floor(10^6*(L20-361)) =",
      10**6*(a20[t+1]-a19[t]-361*a20[t])//a20[t])

def B20(s):
    return a20[s+1]-a19[s]

counts = [[0,0,0] for _ in range(3)]
first = [None]*3
for s in range(K,t):
    b19 = a19[s+1]-a18[s]
    values = (a19[s]*a20[s+1]-a20[s]*a19[s+1],
              B20(s)*a19[s]-b19*a20[s],
              B20(s+1)*a20[s]-B20(s)*a20[s+1])
    for i,z in enumerate(values):
        counts[i][0 if z>0 else 1 if z==0 else 2] += 1
        if z<0 and first[i] is None:
            first[i] = (s,z)
print("Column-20 finite remainders (+,0,-), TP2 / column L / size L:",counts)
print("First failures:",first)
assert first==[None]*3

# Independent full ordered convolutions at the first new n, not a check
# of a surrogate minor. Compute all needed columns from the Toda identity.
from math import comb
w,d = 201,21
T = w+K
sq,df = [],[]
for n in range(T+1):
    b = [comb(n,i) for i in range(n+1)]
    sq.append([z*z for z in b])
    df.append([(b[i]-(b[i-1] if i else 0))**2 for i in range(n//2+1)])
prev,cur = [1]+[0]*T,[1]*(T+1)
rows = [[0]*(K+1) for _ in range(w+2)]
for n in range(1,w+2):
    rows[n][1]=1
for k in range(1,K):
    hi = T-k
    nxt = fac[:k+2]+[0]*(hi-k-1)
    for n in range(k+2,hi+1):
        nxt[n] = (sum(c*cur[i]*cur[n+1-i] for i,c in enumerate(df[n]))
                  -sum(sq[n][i]*prev[i]*nxt[n-i] for i in range(1,n+1)))
    for n in range(k+1,w+2):
        rows[n][k+1] = nxt[n]-cur[n]
    prev,cur = cur,nxt
assert all(rows[n][20]==a20[n] for n in range(1,w+2))
D = [sum(rows[m-1][i]*rows[w+1][d-i]-rows[m][i]*rows[w][d-i]
         for i in range(1,d)) for m in range(2,w+1)]
print("Full d=21 at n=201: positive / zero / negative:",
      sum(x>0 for x in D),D.count(0),sum(x<0 for x in D))
assert min(D)>0
```
