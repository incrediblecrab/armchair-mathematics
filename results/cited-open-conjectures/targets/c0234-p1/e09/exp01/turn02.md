```python
from itertools import product
from random import Random
from collections import Counter

class Field:
    def __init__(self,p,e):
        self.p,self.e,self.q = p,e,p**e
        q = self.q
        self.mod = None
        if e == 1:
            self.add = lambda a,b:(a+b)%p
            self.neg = lambda a:(-a)%p
            self.mul = lambda a,b:a*b%p
            self.inv = lambda a:pow(a,-1,p)
            return
        digits = [tuple(x//p**j%p for j in range(e)) for x in range(q)]
        weights = [p**j for j in range(e)]
        def pack(v):
            return sum(x*y for x,y in zip(v,weights))
        for code in range(1,q):
            f = digits[code]
            if not f[0]:
                continue
            orbit,seen,x = [],set(),1
            while x and x not in seen:
                orbit.append(x)
                seen.add(x)
                v = digits[x]
                x = pack(((a-v[-1]*b)%p for a,b in zip((0,)+v[:-1],f)))
            if len(orbit) == q-1:
                assert x == 1
                self.mod = f+(1,)
                break
        assert self.mod is not None
        lg = [None]*q
        for i,x in enumerate(orbit):
            lg[x] = i
        ex = orbit*2
        self.mul = lambda a,b:ex[lg[a]+lg[b]] if a and b else 0
        self.inv = lambda a:ex[q-1-lg[a]]
        if p == 2:
            self.add = lambda a,b:a^b
            self.neg = lambda a:a
        else:
            neg = [pack([(-x)%p for x in v]) for v in digits]
            self.neg = lambda a:neg[a]
            self.add = lambda a,b:pack(((x+y)%p for x,y in zip(digits[a],digits[b])))

    def power(self,a,j):
        v = 1
        while j:
            if j&1:
                v = self.mul(v,a)
            a = self.mul(a,a)
            j >>= 1
        return v

def experiment(p,e,m):
    F = Field(p,e)
    q,n,r = F.q,2*m,m-1
    add,mul,neg,inv = F.add,F.mul,F.neg,F.inv
    rng = Random(260312+10000*m+q)
    def sub(x,y):
        return add(x,neg(y))
    def trim(f):
        while f and not f[-1]:
            f.pop()
        return f
    def scale(f,a):
        return trim([mul(a,v) for v in f])
    def axpy(f,a,g,h=0):
        out = f[:] + [0]*max(0,len(g)+h-len(f))
        for i,v in enumerate(g,h):
            out[i] = add(out[i],mul(a,v))
        return trim(out)
    def pmul(f,g):
        out = []
        for j,v in enumerate(g):
            if v:
                out = axpy(out,v,f,j)
        return out
    def divmodp(f,g):
        assert g
        f = f[:]
        quot = [0]*max(0,len(f)-len(g)+1)
        iv = inv(g[-1])
        while len(f) >= len(g):
            j = len(f)-len(g)
            quot[j] = mul(f[-1],iv)
            f = axpy(f,neg(quot[j]),g,j)
        return trim(quot),f
    def gcd(f,g):
        while g:
            f,g = g,divmodp(f,g)[1]
        return scale(f,inv(f[-1])) if f else []
    def powmod(f,j,g):
        a = [1]
        while j:
            if j&1:
                a = divmodp(pmul(a,f),g)[1]
            j >>= 1
            if j:
                f = divmodp(pmul(f,f),g)[1]
        return a
    def peel(A,b):
        w = []
        for j in range(n,0,-1):
            if len(A) != j//2+1 or len(b) != (j+1)//2:
                return None
            if j%2 == 0:
                v = mul(A[-1],inv(b[-1]))
                A = axpy(A,neg(v),b,1)
            else:
                v = mul(b[-1],inv(A[-1]))
                b = axpy(b,neg(v),A)
            w.append(v)
        assert A == [1] and b == []
        return w[::-1]
    def replay(w,k):
        l,z = [0]*(k+1),[0]*(k+1)
        seen = [set(),set()]
        for j,v in enumerate(w+[neg(x) for x in w]):
            side = j%2
            a,other = (z,l) if side else (l,z)
            seen[side].add(tuple(a))
            a[0] = add(a[0],v)
            for i in range(2,k+1):
                h = mul(z[0],l[i-2]) if i%4 >= 2 else mul(l[0],z[i-2])
                a[i] = sub(h,other[i])
                if i == 2 and not side:
                    a[1] = a[2]
            assert l[1] == l[2] and z[1] == 0
            assert all(add(l[i],z[i]) == (mul(z[0],l[i-2]) if i%4 >= 2 else mul(l[0],z[i-2]))
                       for i in range(2,k+1))
        assert not any(l+z) and [len(s) for s in seen] == [n,n]
    def certify(D,b):
        A = axpy(D,1,[1],m)
        w = peel(A,b)
        if w is None:
            return None
        aa,bb,cc,dd = [1],[],[],[1]
        for j,v in enumerate(w):
            if j%2:
                aa,cc = axpy(aa,v,bb,1),axpy(cc,v,dd)
            else:
                bb,dd = axpy(bb,v,aa),axpy(dd,v,cc,1)
        assert (aa,bb,dd) == (A,b,D)
        assert axpy(pmul(A,D),neg(1),pmul(b,cc),1) == [1]
        for k in (2*n-5,2*n-4):
            replay(w,k)
        return w
    def bpoly(ts):
        f = [1]
        for t in ts:
            f = axpy(f,neg(t),f,1)
        return f
    roots = {}
    for u in range(q):
        roots.setdefault(mul(u,add(u,1)),[]).append(u)
    pool = [(t,roots[F.power(t,n)]) for t in range(1,q) if F.power(t,n) in roots]
    if len(pool) >= r:
        for attempt in range(8):
            nodes = pool[:r] if not attempt else sorted(rng.sample(pool,r))
            ts = [t for t,rr in nodes]
            b = bpoly(ts)
            basis = []
            for i,t in enumerate(ts):
                others = ts[:i]+ts[i+1:]
                den = t
                for x in others:
                    den = mul(den,sub(t,x))
                basis.append(scale(bpoly(others),inv(den)))
            flips = [i for i,(_,rr) in enumerate(nodes) if len(rr) == 2]
            for mask in range(1<<len(flips)):
                us = [rr[0] for _,rr in nodes]
                for bit,i in enumerate(flips):
                    if mask>>bit&1:
                        us[i] = nodes[i][1][1]
                D = b[:]
                for u,v in zip(us,basis):
                    D = axpy(D,u,v,1)
                w = certify(D,b)
                if w:
                    return ("split",len(pool),attempt,mask),F.mod,b,D,w

    # A degree-r irreducible divisor of (D(D+Y^m)-1)/Y is one full
    # Frobenius orbit of reciprocal nodes. No extension root choices needed.
    total = (q-1)*q**(r-1)
    if total <= 20000:
        codes = list(range(q**(r-1),q**r))
        rng.shuffle(codes)
        codes = codes[:4000]
    else:
        codes = rng.sample(range(q**(r-1),q**r), min(4000,total))
    candidates = 0
    Y = [0,1]
    for attempt,code in enumerate(codes,1):
        D = [1]+[code//q**i%q for i in range(r)]
        A = axpy(D,1,[1],m)
        ad = pmul(A,D)
        assert ad[0] == 1
        f = ad[1:]
        v,small = Y,[]
        for j in range(1,r+1):
            v = powmod(v,q,f)
            if r%j == 0:
                g = gcd(f,axpy(v,neg(1),Y))
                if j < r and len(g)>1:
                    small.append(g)
        for t in small:
            g = divmodp(g,gcd(g,t))[0]
        if len(g) != r+1:
            continue
        b = scale(g,inv(g[0]))
        assert not divmodp(f,b)[1]
        candidates += 1
        w = certify(D,b)
        if w:
            return ("orbit",len(pool),attempt,candidates),F.mod,b,D,w
    return ("not found",len(pool),len(codes),candidates),F.mod,None,None,None

for m,cut,prime_repairs in ((5,424,[5,7]),(7,1097,[5,7,11]),(8,1599,[5,7,11,13,17])):
    fields = [(p,1) for p in prime_repairs]
    for p in (2,3):
        e = 2
        while p**e < cut:
            fields.append((p,e))
            e += 1
    counts = Counter()
    for p,e in sorted(fields,key=lambda pe:pe[0]**pe[1]):
        q = p**e
        info,mod,b,D,w = experiment(p,e,m)
        counts[info[0]] += 1
        if info[0] != "split" or q <= 19:
            print("n,q",2*m,q,info,"field modulus,b,D,w (ascending coefficients)",mod,b,D,w,flush=True)
        else:
            print("n,q",2*m,q,info,flush=True)
    print("n",2*m,"remaining-field result",dict(counts),flush=True)
```
