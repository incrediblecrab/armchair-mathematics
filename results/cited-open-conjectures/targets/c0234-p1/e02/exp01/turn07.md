```python
from random import Random
from time import monotonic

# A positive-only ordering of opposite-start half-walk endpoints for odd n.
# In X with t=X^2, use S(d)=[[dX,1],[1,0]]. If the product for the left
# word is [[A,B],[C,D]] and A-lambda*D is a degree-n monomial, the candidate
# right word is the reverse, scaled alternately by 1/lambda and lambda.
# Both halves, the join, and the full circuit are checked separately via (1).
#
# Prioritize folded left words u,c,scaled(reverse(u)). To index u, split a
# degree-(n-1)/2 divisor of X^n+b into its two parity parts and run Euclid.
# This is a sieve, never an exhaustive test of the two endpoint sets.
class Field:
    def __init__(self,q):
        self.q = q
        if q == 4:
            self.bits = 2
            m = ((1<<2048)-1)//3
            def sc(x,c):
                if c<2:
                    return x if c else 0
                y = ((x&m)<<1)^(((x>>1)&m)*3)
                return y if c==2 else x^y
            self.sc = sc
            self.add = self.sub = lambda x,y: x^y
        else:
            self.bits = 4
            m = ((1<<4096)-1)//15
            def red(x):
                return x-5*(((x+3*m)>>3)&m)
            self.add = lambda x,y: red(x+y)
            self.sub = lambda x,y: red(x+5*m-y)
            def sc(x,c):
                if c<2:
                    return x if c else 0
                if c==4:
                    return self.sub(0,x)
                v = self.add(x,x)
                return v if c==2 else self.sub(0,v)
            self.sc = sc
        self.inv = [0]+[next(b for b in range(1,q) if self.sc(a,b)==1)
                       for a in range(1,q)]
        self.X = 1<<self.bits
        self.mask = self.X-1
        self.even = sum(self.mask<<(2*j*self.bits) for j in range(256))
    def deg(self,x):
        return (x.bit_length()-1)//self.bits
    def lc(self,x):
        return x>>(self.bits*self.deg(x))
    def monic(self,x):
        return self.sc(x,self.inv[self.lc(x)])
    def mul(self,x,y):
        if self.deg(x)<self.deg(y):
            x,y = y,x
        tab = [self.sc(x,c) for c in range(self.q)]
        z = j = 0
        while y:
            z = self.add(z,tab[y&self.mask]<<j)
            j += self.bits
            y >>= self.bits
        return z
    def divrem(self,x,y):
        d = self.deg(y)
        inv = self.inv[self.lc(y)]
        tab = [self.sc(y,c) for c in range(self.q)]
        z = 0
        while x and self.deg(x)>=d:
            j = self.bits*(self.deg(x)-d)
            c = self.sc(self.lc(x),inv)
            z |= c<<j
            x = self.sub(x,tab[c]<<j)
        return z,x
    def exact(self,x,y):
        z,r = self.divrem(x,y)
        assert not r
        return z
    def gcd(self,x,y):
        while y:
            x,y = y,self.divrem(x,y)[1]
        return self.monic(x)
    def power(self,x,k,f):
        y = 1
        while k:
            if k&1:
                y = self.divrem(self.mul(y,x),f)[1]
            k >>= 1
            if k:
                x = self.divrem(self.mul(x,x),f)[1]
        return y

def factor_binomial(F,n,c,rng):
    p = 2 if F.q==4 else 5
    e = 1
    while n%p==0:
        n //= p
        e *= p
    f = (1<<(n*F.bits))|c
    def split(f,d):
        if F.deg(f)==d:
            yield f
            return
        while True:
            u = sum(rng.randrange(F.q)<<(j*F.bits) for j in range(F.deg(f)))
            if F.q==4:
                v = u
                for _ in range(2*d-1):
                    v = F.add(u,F.power(v,2,f))
            else:
                v = F.sub(F.power(u,(5**d-1)//2,f),1)
            g = F.gcd(v,f)
            if g not in (1,f):
                break
        yield from split(g,d)
        yield from split(F.exact(f,g),d)
    d,a = 1,F.X
    factors = []
    while 2*d<=F.deg(f):
        a = F.power(a,F.q,f)
        g = F.gcd(f,F.sub(a,F.X))
        if g!=1:
            factors.extend(split(g,d))
            f = F.exact(f,g)
            if f==1:
                break
            a = F.divrem(a,f)[1]
        d += 1
    if f!=1:
        factors.append(f)
    check = 1
    for g in factors:
        check = F.mul(check,g)
    assert check==(1<<(n*F.bits))|c
    return factors,e

def divisors(F,fs,e,target,rng):
    fs = fs[:]
    rng.shuffle(fs)
    N = len(fs)
    ways = [[0]*(target+1) for _ in range(N+1)]
    ways[N][0] = 1
    for i in reversed(range(N)):
        d = F.deg(fs[i])
        for j in range(target+1):
            ways[i][j] = sum(ways[i+1][j-k*d] for k in range(min(e,j//d)+1))
    def visit(i,j,x):
        if not j:
            yield x
            return
        d = F.deg(fs[i])
        for k in range(min(e,j//d)+1):
            if ways[i+1][j-k*d]:
                yield from visit(i+1,j-k*d,x)
            if k<min(e,j//d):
                x = F.mul(x,fs[i])
    return visit(0,target,1) if ways[0][target] else iter(())

def prefix(F,f,h):
    f = F.sc(f,F.inv[f&F.mask])
    a = f&F.even
    b = f^a
    if h&1:
        a,b = b,a
    w = []
    for j in range(h,0,-1):
        if F.deg(a)!=j or F.deg(b)!=j-1:
            return None
        d = F.sc(F.lc(a),F.inv[F.lc(b)])
        a,b = b,F.sub(a,F.sc(b,d)<<F.bits)
        w.append(d)
    assert (a,b)==(1,0)
    return w

def product(F,w):
    a,b,c,d = 1,0,0,1
    for y in w:
        a,b,c,d = (F.add(F.sc(a,y)<<F.bits,b),a,
                   F.add(F.sc(c,y)<<F.bits,d),c)
    return a,b,c,d

def certify(F,n,w,z):
    k = 2*n-4
    def step(e,left,d):
        l,r = e
        if left:
            x = F.add(l[0],d)
            l = [x,F.sub(F.sc(r[0],x),r[2])]+[0]*(k-1)
        else:
            r = [F.add(r[0],d),0]+[0]*(k-1)
        for i in range(2,k+1):
            rhs = F.sc(r[0],l[i-2]) if i%4>=2 else F.sc(l[0],r[i-2])
            if left:
                l[i] = F.sub(rhs,r[i])
            else:
                r[i] = F.sub(rhs,l[i])
            assert F.add(l[i],r[i])==rhs
        assert l[1]==l[2] and r[1]==0
        return l,r
    zero = ([0]*(k+1),[0]*(k+1))
    a = b = zero
    for j,(d,e) in enumerate(zip(w,z,strict=True)):
        a = step(a,not j%2,d)
        b = step(b,bool(j%2),e)
    assert a==b
    word = w+[F.sub(0,v) for v in reversed(z)]
    a,vs = zero,set()
    for j,d in enumerate(word):
        assert 0<d<F.q
        vs.add((j%2,tuple(a[1-j%2])))
        a = step(a,not j%2,d)
    assert a==zero and len(vs)==2*n
    return ''.join(map(str,word))

def search(F,n,until):
    h = n//2
    rng = Random(1070700+F.q*1000+n)
    cutoff = (1<<(F.bits*n))-1
    tried = normal = 0
    for b in range(1,F.q):
        fs,e = factor_binomial(F,n,b,rng)
        for f in divisors(F,fs,e,h,rng):
            if monotonic()>until:
                return False,tried,normal
            tried += 1
            u = prefix(F,f,h)
            if u is None:
                continue
            normal += 1
            for d in range(1,F.q):
                v = [F.sc(y,d if i%2==0 else F.inv[d]) for i,y in enumerate(u[::-1])]
                for c in range(1,F.q):
                    w = u+[c]+v
                    a,_,_,g = product(F,w)
                    for lam in range(1,F.q):
                        if (a&cutoff)!=F.sc(g,lam):
                            continue
                        z = [F.sc(y,F.inv[lam] if j%2==0 else lam)
                             for j,y in enumerate(w[::-1])]
                        s = certify(F,n,w,z)
                        print(f"HIT q={F.q} n={n} k={2*n-4} divisor_index={tried} "
                              f"vertices={2*n} final=zero word={s}",flush=True)
                        return True,tried,normal
    return False,tried,normal

start = monotonic()
fields = {q:Field(q) for q in (4,5)}
todo = {4:[55,59,69,71,73,75,77,79]+list(range(81,182,2)),
        5:[65,67,69,71,73,75,77,79]+list(range(81,182,2))}
for n in sorted(set(todo[4]+todo[5])):
    for q in (4,5):
        if n not in todo[q]:
            continue
        if monotonic()>start+250:
            raise SystemExit
        ok,tried,normal = search(fields[q],n,min(start+250,monotonic()+3))
        if not ok:
            print(f"PARTIAL q={q} n={n} folded indices={tried} normal={normal}; "
                  "not an endpoint disjointness certificate",flush=True)
```
