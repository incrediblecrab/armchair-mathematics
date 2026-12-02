```python
from itertools import product
from math import comb, factorial, gcd
from functools import reduce
from fractions import Fraction
from time import monotonic
import sympy as sp

start = monotonic()
V = (0, 1, 3, 9)
pts = list(product(range(3), repeat=2))
lines = [sum(1 << i for i,(x,y) in enumerate(pts)
             if (x == c if d == 0 else (y-(d-1)*x)%3 == c))
         for d in range(4) for c in range(3)]
T = 511
group = []
burnside = 0
for a,b,c,d in product(range(3), repeat=4):
    if (a*d-b*c)%3 == 0:
        continue
    for p,q in pts:
        image = [1 << (3*((a*x+b*y+p)%3)+(c*x+d*y+q)%3) for x,y in pts]
        perm = [0]*512
        for I in range(1,512):
            bit = I & -I
            perm[I] = perm[I^bit] | image[bit.bit_length()-1]
        g = [lines.index(perm[L]) for L in lines]
        seen = set()
        cycles = 0
        for i in range(12):
            if i not in seen:
                cycles += 1
                while i not in seen:
                    seen.add(i)
                    i = g[i]
        burnside += 4**cycles
        tab = tuple(tuple(sum(((z >> (2*i)) & 3) << (2*g[3*j+i]) for i in range(3))
                          for z in range(64)) for j in range(4))
        group.append((perm,tab))
assert len(group) == 432 and burnside%432 == 0
print("Burnside orbit total:", burnside//432, flush=True)

rep = [min(perm[I] for perm,_ in group) for I in range(512)]
reps = set(rep)
stab = {J:[tab for perm,tab in group if perm[J] == J] for J in reps}
proj = []
for I,C in enumerate(rep):
    mask = sum(3 << (2*j) for j,L in enumerate(lines) if C & L == L)
    tab = next(tab for perm,tab in group if perm[I] == C)
    proj.append(tuple(tuple(z & mask for z in row) for row in tab))

cache = {J:{} for J in reps}
cache[0][0] = (0,(1,))
plan = {}
for J in reps:
    row = []
    I = J
    while I:
        I = (I-1) & J
        diff = I^J
        kids = tuple(I | (1 << b) for b in range(9) if diff >> b & 1)
        C = rep[I]
        row.append((I,I.bit_count(),kids,C,cache[C],*proj[I]))
    plan[J] = row

weight = [sum(V[(z>>(2*j))&3] for j in range(3)) for z in range(64)]
fac = [factorial(i) for i in range(118)]
rise = [[fac[b]//fac[a] if b >= a else 0 for b in range(118)] for a in range(118)]
qgamma = [tuple((-1)**i * comb(k-i,i) for i in range(k//2+1)) for k in range(10)]

def calc(J,m):
    a,b,c,d = m&63,(m>>6)&63,(m>>12)&63,m>>18
    r = J.bit_count()
    n = r + weight[a]+weight[b]+weight[c]+weight[d]
    size = [0]*(J+1)
    w = [0]*(J+1)
    size[J],w[J] = n,1
    sums = [[0]*(k//2+1) for k in range(r)]
    for I,k,kids,C,store,A,B,Cc,D in plan[J]:
        code = A[a] | B[b] | Cc[c] | D[d]
        entry = store.get(code)
        if entry is None:
            entry = calc(C,code)
        si,f = entry
        size[I] = si
        rr = rise[si]
        # w[I] = u(I,J) n!/si!.  Each gap-order denominator
        # product divides (n-si)!, since its factors strictly decrease.
        num = sum(w[K]*rr[size[K]] for K in kids)
        wi,rem = divmod(num,n-si)
        assert not rem
        w[I] = wi
        acc = sums[k]
        for j,z in enumerate(f):
            acc[j] += wi*z
    # F = (u A)^(-1). For proper J return n! times gamma(F[0,J]).
    # At the top, H=F(u B); xH=F(u C) off diagonal, C_e=(-1)^e.
    # Subtracting eliminates F[0,top], giving the last gap qgamma[e-1].
    top = int(J == T)
    out = [0]*((r-top)//2+1)
    for k,acc in enumerate(sums):
        e = r-k
        sign = 1 if e%2 else -1
        for i,z in enumerate(qgamma[e-top]):
            for j,v in enumerate(acc):
                out[i+j] += sign*z*v
    entry = (n,tuple(out))
    if not top:
        for A,B,C,D in stab[J]:
            cache[J][A[a] | B[b] | C[c] | D[d]] = entry
    return entry

def encode(weights):
    return sum(V.index(w) << (2*i) for i,w in enumerate(weights))

def decode(m):
    return tuple(V[(m>>(2*i))&3] for i in range(12))

mcheck = encode((9,0,0,3,0,0,0,1,0,0,9,0))
n,g = calc(T,mcheck)
baseline = (5118952568730000,934250640050202620,13087866822551948876,
            26605681048123414261,4556504691642484526)
assert all(z*116570932618140000 == v*fac[n] for z,v in zip(g,baseline))
assert calc(T,0)[1] == tuple(z*fac[9] for z in (1,494,11616,34304,7936))
print("Independent bottom-row factorial-scaled inversion agrees on both reference cases.",flush=True)

def ev(g,n,d):
    v = g[4]
    powd = d
    for z in (g[3],g[2],g[1],g[0]):
        v = v*n + powd*z
        powd *= d
    return v

x = sp.Symbol("t")
eps = sp.Rational(1,2**24)
def isolate(g):
    h = reduce(gcd,g)
    return sp.Poly.from_list([z//h for z in reversed(g)],gens=x,domain=sp.ZZ).intervals(eps=eps)

def ends(ab):
    return tuple((int(z.p),int(z.q)) for z in ab)

vis = bytearray(1<<24)
count = failed = nonpos = 0
boxes = None
witness = None
minmargin = [None]*3
seps = ((-3,1),(-1,4),(-1,22))
for m in range(1<<24):
    if vis[m]:
        continue
    a,b,c,d = m&63,(m>>6)&63,(m>>12)&63,m>>18
    for A,B,C,D in stab[T]:
        vis[A[a] | B[b] | C[c] | D[d]] = 1
    n,g = calc(T,m)
    count += 1
    nonpos += int(min(g)<=0)
    vals = [sgn*ev(g,i,j) for (i,j),sgn in zip(seps,(-1,1,-1))]
    if min(g[0],g[4],*vals) <= 0:
        failed += 1
        if failed <= 6:
            print("separator exception (local only)",decode(m),g,isolate(g),flush=True)
        continue
    for j,((a1,b1),v) in enumerate(zip(seps,vals)):
        scale = ev(g,-a1,b1)
        old = minmargin[j]
        if old is None or v*old[1] < old[0]*scale:
            minmargin[j] = v,scale,m
    if boxes is None:
        boxes = [list(ends(ab)) for ab,mult in isolate(g)]
        assert len(boxes)==4
        witness = [[m,m] for _ in boxes]
    else:
        changes = [(i,j) for i,box in enumerate(boxes) for j,endpoint in enumerate(box)
                   if (-1)**(i+j)*ev(g,*endpoint)<0]
        if changes:
            iso = isolate(g)
            assert len(iso)==4 and all(k==1 for _,k in iso)
            for i,j in changes:
                boxes[i][j] = ends(iso[i][0])[j]
                witness[i][j] = m
    if count%10000 == 0:
        print("orbits finished",count,"elapsed seconds",round(monotonic()-start,1),flush=True)

assert count == burnside//432 and vis.count(1)==4**12
print("complete: orbits, labeled patterns, separator exceptions, nonpositive-coefficient cases:",
      count,vis.count(1),failed,nonpos)
for i,(box,ms) in enumerate(zip(boxes,witness)):
    print("root",i+1,"certified outer endpoints",*[str(Fraction(*z)) for z in box],
          "witnesses",*[decode(m) for m in ms])
for sep,(u,v,m) in zip(seps,minmargin):
    print("separator",Fraction(*sep),"minimum signed G(t)/G(-t)",Fraction(u,v),"at",decode(m))
n,g = calc(T,(1<<24)-1)
h = reduce(gcd,g)
print("all-nine local scale and primitive gamma:",Fraction(h,fac[n]),tuple(v//h for v in g))
print("elapsed seconds",round(monotonic()-start,2))
```
