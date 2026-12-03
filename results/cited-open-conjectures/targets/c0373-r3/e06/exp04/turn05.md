```python
from math import comb, factorial
from collections import Counter

E, J, N = 142, 7, 401
M, S = 15, 1 << 180

def golden(A,B):
    return 2*A >= 3*B and (2*A-3*B)**2 >= 5*B*B

def endpoint(n):
    g, p = [], []
    for e in range(E+1):
        if not e:
            v = 1
        else:
            a = ((n-e+1)**2-2*n)*g[e-1]
            if e>=3: a += (2*n-(n-e+3)**2)*g[e-3]
            if e>=4: a += (2*n-e+4)*g[e-4]
            v,rem = divmod(a,e)
            assert rem == 0
        g.append(v)
        p.append(v+(p[-1] if p else 0))
        direct = sum((-1)**(e-t)*comb(n,t)**2*factorial(t)*comb(2*n-2*t-1,e-t)
                     for t in range(e+1))
        assert p[-1] == direct > 0
    return p

def exact_stops(a):
    out = []
    for j in range(J+1):
        B = [0]+[u*v for u,v in zip(a,a[2:])]
        A = [u*u for u in a[:-1]]
        assert all(x>y for x,y in zip(A,B))
        out.append([golden(x,y) for x,y in zip(A,B)])
        if j==J:
            print("last depth ratios near limiting transition, floor(10^9*rho):",
                  [(d,10**9*A[d]//B[d]) for d in range(129,len(A))],flush=True)
        a = [x-y for x,y in zip(A,B)]
    return out

endpoint(N)
target = exact_stops([factorial(E)//factorial(e) for e in range(E+1)])
print("limiting golden tests: last passing defect by depth",
      [max(i for i,v in enumerate(t) if v) for t in target],flush=True)

# F=sum_e P_{n,n-e} z^e in the stable range. Its finite shoulder sum
# is the expansion of n! z^n L_n(2-z-1/z)/(1-z). The Laguerre ODE
# gives the recurrence in endpoint() for g_e=[z^e](1-z)F.
# For cell N/n=(i+x)/2^b, lift that same recurrence, exactly, in
# Z[x]/(x^(M+2)), scaling coefficient e by e! (i+x)^(2e).
def pmul(a,b,L):
    q = [0]*min(len(a)+len(b)-1,L)
    for j,c in enumerate(a):
        if j>=len(q): break
        for h in range(min(len(b),len(q)-j)):
            q[j+h] += c*b[h]
    return q

def addto(a,b):
    if len(b)>len(a): a.extend([0]*(len(b)-len(a)))
    for j,c in enumerate(b): a[j] += c

def ceil(a,b): return -((-a)//b)

def models(b,i):
    K, L = N<<b, M+2
    y = [[comb(h,j)*i**(h-j) for j in range(h+1)] for h in range(9)]
    # Coefficients of ((K-h*y)^2-2*K*y) at y=i+x.
    def quad(h):
        return [(K-h*i)**2-2*K*i,-2*h*(K-h*i)-2*K,h*h]
    gs, fs, result = [], [1], []
    for e in range(E+1):
        if e==0:
            g = [1]
        else:
            g = pmul(quad(e-1),gs[-1],L)
            if e>=3:
                u = pmul(y[4],quad(e-3),L)
                addto(g,pmul([-(e-1)*(e-2)*v for v in u],gs[-3],L))
            if e>=4:
                u = pmul(y[7],[2*K-(e-4)*i,4-e],L)
                addto(g,pmul([(e-1)*(e-2)*(e-3)*v for v in u],gs[-4],L))
            fs = pmul([e*v for v in y[2]],fs,L)
            addto(fs,g)
        gs.append(g)
        c = fs+[0]*(L-len(fs))
        z = c[0]
        assert z>0 and all((-1)**j*v>=0 for j,v in enumerate(c))
        # RSK and hooks express fs as a positive sum of products of
        # K-root*(i+x), 0<=root<2e. All derivatives alternate on the cell,
        # so the first omitted Taylor term bounds its entire remainder.
        result.append((z,([S*v//z for v in c[:-1]],
                          ceil(S*abs(c[-1])+sum(S*v%z for v in c[:-1]),z))))
    return result

def norm(a): return sum(map(abs,a))
def lower(p): return p[0][0]+sum(min(v,0) for v in p[0][1:])-p[1]
def upper(p): return p[0][0]+sum(max(v,0) for v in p[0][1:])+p[1]
def comp(p): return [S-p[0][0]]+[-v for v in p[0][1:]],p[1]

def conv(a,b):
    c = [0]*(2*M+1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j] += x*y
    return c

def times(p,q):
    a,h = p
    b,k = q
    v = conv(a,b)
    err = norm(a)*k+norm(b)*h+h*k+norm(v[M+1:])+sum(x%S for x in v[:M+1])
    return [x//S for x in v[:M+1]],ceil(err,S)

class Refine(Exception): pass

def divide(p,q):
    a,h = p
    b,k = q
    low = lower(q)
    if low<=0: raise Refine
    c = []
    for i in range(M+1):
        c.append((S*a[i]-sum(b[j]*c[i-j] for j in range(1,i+1)))//b[0])
    v = conv(b,c)
    residual = sum(abs(S*x-y) for x,y in zip(a,v))+norm(v[M+1:])
    return c,ceil(h*S+k*norm(c)+residual,low)

def scale(p,u,v):
    a,h = p
    return [u*x//v for x in a],ceil(u*h+sum(u*x%v for x in a),v)

def cell(b,i):
    g = models(b,i)
    v = [([0]*(M+1),0)]
    for e in range(1,E):
        z,p = g[e]
        zl,pl = g[e-1]
        zr,pr = g[e+1]
        v.append(scale(divide(times(pl,pr),times(p,p)),e*zl*zr,(e+1)*z*z))
    ans = []
    for j in range(J+1):
        w = [comp(p) for p in v]
        ub = [upper(p) for p in v]
        if max(ub)>=S: raise Refine
        if any(t and not golden(S,B) for t,B in zip(target[j],ub,strict=True)):
            raise Refine
        ans.append(ub)
        if j<J:
            nv = [v[0]]
            for d in range(1,len(v)-1):
                h = divide(v[d],w[d])
                nv.append(times(times(h,h),times(w[d-1],w[d+1])))
            v = nv
    return ans

stack = [(6,i) for i in reversed(range(64))]
hist = Counter()
worst = [[0]*len(t) for t in target]
while stack:
    b,i = stack.pop()
    try:
        ans = cell(b,i)
    except Refine:
        if b>=13: raise RuntimeError(("unresolved",b,i))
        stack.extend([(b+1,2*i+1),(b+1,2*i)])
        continue
    hist[b] += 1
    for a,c in zip(worst,ans):
        for j,v in enumerate(c): a[j] = max(a[j],v)
    if sum(hist.values())%32==0:
        print("certified through N/n =",(i+1,1<<b),flush=True)

assert sum(v*(1<<(max(hist)-b)) for b,v in hist.items())==1<<max(hist)
print("complete cover",dict(hist),"all real n >=",N,flush=True)
for j,a in enumerate(worst):
    h = next((d for d,B in enumerate(a) if not golden(S,B)),len(a))-1
    print("depth",j,"positive next iterate for defects 0..",len(a)-1,
          "golden throughout 0..",h,"certified floor(10^9*lower ratio) at last pass",
          10**9*S//a[h] if h else "infinity",flush=True)
```
