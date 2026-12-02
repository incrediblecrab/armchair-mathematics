```python
from functools import cache
from fractions import Fraction
from math import prod
from itertools import product

T = sorted(((k,i,j) for k,i,j in product(range(6), repeat=3) if k+i+j <= 5), key=sum)
stable = [s for s in range(16) if not s & (s << 1)]
C = [[sum((-1)**(5-h-m.bit_count()) for s in stable
          if s.bit_count() == h and not s & m) for h in range(3)] for m in range(32)]

@cache
def den(q,i):
    return prod(q**i-q**j for j in range(i))

@cache
def G(q,n,i):
    return 0 if i>n else prod(q**n-q**j for j in range(i))//den(q,i)

def N(q,y,t):
    d,a,b = y
    k,i,j = t
    if k>d or i>a or j>b:
        return 0
    return G(q,d,k)*G(q,a,i)*G(q,b,j)*q**((d-k)*(i+j))

@cache
def weights(q):
    flags, out = {}, []
    for t in T:
        r = sum(t)
        f = {0:1}
        for u,fu in flags.items():
            n = N(q,t,u)
            if sum(u) and n:
                bit = 1 << (sum(u)-1)
                for m,v in fu.items():
                    f[m|bit] = f.get(m|bit,0) + n*v
        flags[t] = f
        bit = 1 << (r-1) if r else 0
        out.append(tuple(sum(v*C[m|bit][h] for m,v in f.items()) for h in range(3)))
    return out

def gamma(q,y):
    g = [0]*3
    for t,w in zip(T,weights(q)):
        n = N(q,y,t)
        if n:
            for h in range(3):
                g[h] += n*w[h]
    return tuple(g)

def disc(g):
    u,v,w = g
    return v*v-4*u*w

def show(q,y):
    g = gamma(q,y)
    u,v,w = g
    print("q,d,a,b =", (q,*y), "gamma =", g, "Delta =", disc(g),
          "H* ascending =", (u,5*u+v,10*u+3*v+w,10*u+3*v+w,5*u+v,u))

for q in (2,3,5):
    show(q,(1,3,3))

qs = (2,3,4,5,7,8,9,11,16,25,32,49,64,101,256)
dims = (*range(1,9),12,24)
best = None
tested = 0
for q in qs:
    for d,a,b in product(dims,repeat=3):
        if a>b or d+a+b<6:
            continue
        g = gamma(q,(d,a,b))
        D = disc(g)
        tested += 1
        if D<0:
            show(q,(d,a,b))
            raise SystemExit("NEGATIVE")
        p = Fraction(D,g[1]**2)
        if best is None or p<best[0]:
            best = (p,(q,d,a,b))
print("finite sweep:",tested,"minimum Delta/gamma1^2:",best)

# Each gamma is degree <=5 in X=q^a at b=a+e. Multiplying it by
# den(q,5)^2 clears all denominators, including at non-power X.
def slice_test(q,d,e):
    L = den(q,5)
    terms = []
    for (k,i,j),w in zip(T,weights(q)):
        if k<=d:
            n = G(q,d,k)*q**((d-k)*(i+j))*(L//den(q,i))*(L//den(q,j))
            terms.append((i,j,tuple(n*c for c in w)))
    def evalg(X):
        A,B = [1],[1]
        for j in range(5):
            A.append(A[-1]*(X-q**j))
            B.append(B[-1]*(q**e*X-q**j))
        out = [0]*3
        for i,j,w in terms:
            n = A[i]*B[j]
            for h in range(3):
                out[h] += n*w[h]
        return tuple(out)
    amin = max(1,(7-d-e)//2)
    for skip in range(5):
        a = amin+skip
        X = q**a
        g = gamma(q,(d,a,a+e))
        assert evalg(X)==tuple(c*L**2 for c in g)
        if disc(g)<0:
            show(q,(d,a,a+e))
            raise SystemExit("NEGATIVE")
        row = [disc(evalg(X+j)) for j in range(11)]
        assert row[0]>0
        co = []
        while row:
            co.append(row[0])
            row = [v-u for u,v in zip(row,row[1:])]
        if min(co)>=0:
            return skip
    return None

hist = {}
fail = []
for q,d,e in product((2,3,4,5,7,8,9,16,32,101),range(1,11),range(13)):
    s = slice_test(q,d,e)
    hist[s] = hist.get(s,0)+1
    if s is None:
        fail.append((q,d,e))
print("infinite a-rays: number by finite prefix length before Newton positivity:",hist)
print("uncertified ray examples:",fail[:12])
```
