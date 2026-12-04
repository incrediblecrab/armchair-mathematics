```python
import math
import time
import mpmath as mp
import sympy as sp

start = time.monotonic()
I = mp.iv
I.dps = 155
R, C = I.mpf, I.mpc
N, X, K = 64, 256, 100
half = R(1)/2

def conj(a):
    return C(a.real, -a.imag)

def poly(co, w):
    v = co[-1]
    for b in reversed(co[:-1]):
        v = v*w + b
    return v

v = [C(0, R(j)/N-half) for j in range(N)]
u = [a/(3+a) for a in v]
D = [C(1)]
for a in u:
    D = [b-conj(a)*c for b,c in zip(D+[0], [0]+D)]
Du = [poly(D, a) for a in u]
invsep = [[C(1)/(u[j+k]-u[j]) for j in range(N-k)] for k in range(1,N)]

# On the rectangle, |w|^2 <= (25/16+1/4)/(49/16+1/4) = 29/53.
# Each individual Blaschke factor instead has modulus^2 <= 41/65.
q = R(3)/4
tail = 4*(R(41)/65)**(N//2)/(1-q)
def slope(co):
    return sum(k*abs(b)*q**(k-1) for k,b in enumerate(co) if k)
LD = slope(D)

# Euler--Maclaurin input intervals at Re(p)=2, for 100 <= T <= 128.
assert 4 * 10**123 < X * (2*K+1) * 4**(2*K)
err = R([-1,1])/10**123
em = []
for k in range(1,K+1):
    b = sp.bernoulli(2*k)/math.factorial(2*k)
    em.append(C(R(int(b.p))/int(b.q)))
ln = [I.log(R(n)) for n in range(1,X+1)]
def cis(t):
    return C(I.cos(t),I.sin(t))
step = [cis(-a/N) for a in ln]

def numerator(T):
    I.dps = 155
    terms = [cis(-T*a)/(n*n) for n,a in enumerate(ln,1)]
    vals = []
    for j in range(N):
        p = C(2,R(T)+R(j)/N)
        corr = em[-1]
        for k in range(K-1,0,-1):
            corr = em[k-1] + ((p+2*k-1)*(p+2*k)/(X*X))*corr
        z = sum(terms[:-1])+terms[-1]*(C(X)/(p-1)+C(half)+p*corr/X)+C(err,err)
        vals.append(Du[j]*(p-1)*z/(p*p))
        if j+1 < N:
            terms = [a*b for a,b in zip(terms,step)]
    dd = [vals[0]]
    for row in invsep:
        vals = [(b-a)*t for a,b,t in zip(vals,vals[1:],row)]
        dd.append(vals[0])
    P = [dd[-1]]
    for j in reversed(range(N-1)):
        P = [a-u[j]*b for a,b in zip([0]+P,P+[0])]
        P[0] += dd[j]
    return P

def certify(T, P):
    I.dps = 35
    LP = slope(P)
    # Coarsen only the evaluation, bounding every omitted term.
    L = 32
    drem = sum(abs(a)*q**k for k,a in enumerate(D) if k >= L)
    prem = sum(abs(a)*q**k for k,a in enumerate(P) if k >= L)
    todo = [(R(3)/4,R(7)/8,R(0),R(1),0)]
    visits = leaves = depth = 0
    while todo:
        a,b,c,d,k = todo.pop()
        visits += 1
        x,y = (a+b)/2,(c+d)/2
        w = C(x-2,y-half)/C(x+1,y-half)
        h = (b-a+d-c)/2
        plo = abs(poly(P[:L],w))-prem-LP*h
        dhi = abs(poly(D[:L],w))+drem+LD*h
        if plo > dhi*(tail+1/(R(5)*T)):
            leaves += 1
            depth = max(depth,k)
        elif k >= 18 or visits > 4096:
            return False, leaves, k
        elif b-a > d-c:
            todo.extend([(a,x,c,d,k+1),(x,b,c,d,k+1)])
        else:
            todo.extend([(a,b,c,y,k+1),(a,b,y,d,k+1)])
    return True, leaves, depth

results = {}
for T in [111,102]+[j for j in range(100,129) if j not in (111,102)]:
    if time.monotonic()-start > 260:
        break
    results[T] = certify(T,numerator(T))
    print("T, proved |zeta|>1/5, leaf count, depth:", T, results[T], flush=True)
print("certified T:", sorted(t for t,r in results.items() if r[0]))
print("total certified leaves:", sum(r[1] for r in results.values() if r[0]))
```
