```python
from math import gcd
from random import Random
from itertools import combinations

rng = Random(260604)

def points(m, bins):
    return [(v, (x+j*u) % m, (y+j*w) % m)
            for L,v,x,y,u,w in bins for j in range(L)]

def valid(m, bins):
    for run in (bins[:4], bins[4:]):
        if any(sum(z[i] for z in run) % m for i in (2,3,4,5)):
            return False
    return (all(gcd(m,u,w) == 1 for _,_,_,_,u,w in bins)
            and len(set(points(m,bins))) == 4*m)

class Exact:
    # Bit (k*4+v)*m*m+y*m+x records an attainable sum of k distinct points.
    def __init__(self,m):
        self.m = m
        self.layer = 4*m*m
        self.mask = M = (1 << ((2*m+1)*self.layer))-1
        def repeated(period, low):
            return (M // ((1 << period)-1))*((1 << low)-1)
        self.X = [repeated(m,m-x) for x in range(m)]
        self.Y = [repeated(m*m,m*(m-y)) for y in range(m)]
        self.V = [repeated(2*h,h) for h in (m*m,2*m*m)]

    def shift(self,D,x,y,v=0):
        m = self.m
        x %= m
        y %= m
        if x:
            a = self.X[x]
            D = ((D&a)<<x) | ((D&(self.mask^a))>>(m-x))
        if y:
            a = self.Y[y]
            D = ((D&a)<<(m*y)) | ((D&(self.mask^a))>>(m*(m-y)))
        for i in range(2):
            if (v>>i)&1:
                a,h = self.V[i], (1<<i)*m*m
                D = ((D&a)<<h) | ((D&(self.mask^a))>>h)
        return D

    def layers(self,bins):
        m = self.m
        D = 1
        for L,v,x,y,u,w in bins:
            widths = [min(m, 1+k*(L-k)) for k in range(L+1)]
            # P[h] is the union of translates by j*b, 0 <= j < h.
            P,h = {1:D},1
            while 2*h <= max(widths):
                P[2*h] = P[h] | self.shift(P[h],h*u,h*w)
                h *= 2
            E = D
            for k in range(1,L+1):
                width = widths[k]
                h = 1 << (width.bit_length()-1)
                Q = P[h]
                if h != width:
                    Q |= self.shift(Q,(width-h)*u,(width-h)*w)
                t = k*(k-1)//2
                Q = self.shift(Q,k*x+t*u,k*y+t*w,v if k%2 else 0)
                E |= Q << (k*self.layer)
            D = E & self.mask
        mask = (1 << self.layer)-1
        return tuple((D >> (k*self.layer)) & mask for k in (2*m-1,2*m))

def rows(m):
    r = (m-1)//2
    return [(L,v,(s*r*d)%m,h%m,d%m,0)
            for s,L in enumerate((r,r+1))
            for v,(d,h) in enumerate(((1,1),(-1,1),(1,-1),(-1,-1)))]

def quartet(m, parallel=False):
    a = [(rng.randrange(m),0 if parallel else rng.randrange(m)) for _ in range(3)]
    return a + [tuple(-sum(z[i] for z in a)%m for i in (0,1))]

def sample(m,kind):
    r = (m-1)//2
    while True:
        if kind == "pair deformation":
            B = rows(m)
            s = rng.randrange(2)
            i,j = rng.sample(range(4),2)
            d = [rng.randrange(m) for _ in range(4)]
            for v,sgn in ((i,1),(j,-1)):
                L,_,*z = B[4*s+v]
                B[4*s+v] = (L,v,*((a+sgn*b)%m for a,b in zip(z,d)))
        else:
            B = []
            for L in (r,r+1):
                a = quartet(m)
                b = quartet(m,kind == "parallel directions")
                B.extend((L,v,*a[v],*b[v]) for v in range(4))
        if valid(m,B):
            return B

def direct(m,B,k):
    bits = 0
    for T in combinations(points(m,B),k):
        v=x=y=0
        for a,b,c in T:
            v ^= a
            x += b
            y += c
        bits |= 1 << ((v*m+y%m)*m+x%m)
    return bits

print("m | family | tested cores | cores avoiding 2m-zero | "
      "cores reaching EVERY (2m-1)-sum | distinct valid extra choices tested over cores | failures")
for m in (3,5,7,9,11,15,17,21):
    solver = Exact(m)
    for kind in ("two rows","pair deformation","parallel directions","unrestricted"):
        trials = 1 if kind == "two rows" else 80
        free = full = failures = 0
        for it in range(trials):
            B = rows(m) if kind == "two rows" else sample(m,kind)
            assert valid(m,B)
            short,long = solver.layers(B)
            if m == 3 and it == 0:
                assert (short,long) == (direct(m,B,2*m-1),direct(m,B,2*m))
            full += short.bit_count() == solver.layer
            if long & 1:
                continue  # This witness works unchanged for every extra.
            free += 1
            A = set(points(m,B))
            bad = [(v,x,y) for v in range(4) for x in range(m) for y in range(m)
                   if (v,x,y) not in A and not
                   (short >> ((v*m+(-y)%m)*m+(-x)%m)) & 1]
            failures += len(bad)
            if bad:
                print("CANDIDATE m,bins,extra,zero-bit,negative-extra-bit:",
                      m,B,bad[0],0,0,flush=True)
                raise SystemExit
        print(m,kind,trials,free,full,trials*(4*m*m-4*m),failures,sep=" | ",flush=True)
```
