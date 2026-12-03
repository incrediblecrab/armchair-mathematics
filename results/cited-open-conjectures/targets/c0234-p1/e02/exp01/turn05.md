```python
from random import Random
from time import monotonic

# F5 polynomials, constant coefficient in the low nibble. All endpoint
# comparisons and replays are exact. A time cutoff gives no negative result.
ONE = ((1 << (4*192))-1)//15
inv = (0,1,3,2,4)

def red(x):
    return x-5*(((x+3*ONE)>>3)&ONE)
def add(x,y):
    return red(x+y)
def sub(x,y):
    return red(x+5*ONE-y)
def sc(x,c):
    if c < 2:
        return x if c else 0
    if c == 4:
        return sub(0,x)
    v = add(x,x)
    return v if c == 2 else sub(0,v)
def deg(x):
    return (x.bit_length()-1)//4
def lc(x):
    return x>>(4*deg(x))
def pmul(x,y):
    if deg(x)<deg(y):
        x,y = y,x
    table = [sc(x,i) for i in range(5)]
    out = shift = 0
    while y:
        out = add(out,table[y&15]<<shift)
        shift += 4
        y >>= 4
    return out
def divrem(x,y):
    assert y
    d,v = deg(y),inv[lc(y)]
    table = [sc(y,i) for i in range(5)]
    out = 0
    while x and deg(x)>=d:
        shift = 4*(deg(x)-d)
        c = lc(x)*v%5
        out |= c<<shift
        x = sub(x,table[c]<<shift)
    return out,x
def exact(x,y):
    z,r = divrem(x,y)
    assert not r
    return z
def powmod(x,j,f):
    a = 1
    while j:
        if j&1:
            a = divrem(pmul(a,x),f)[1]
        j >>= 1
        if j:
            x = divrem(pmul(x,x),f)[1]
    return a
def base5(x):
    y = i = 0
    while x:
        x,r = divmod(x,5)
        y |= r<<(4*i)
        i += 1
    return y

T = 16
atoms = []
for d in range(1,5):
    elems = [base5(i) for i in range(5**d)]
    for tail in elems:
        f = (1<<(4*d))|tail
        if not (tail&15) or any(divrem(f,g)[1]==0 for g,e,_,_ in atoms if 2*e<=d):
            continue
        roots = {divrem(pmul(x,x),f)[1]:x for x in elems}
        assert len(roots)==(5**d+1)//2
        atoms.append((f,d,roots,powmod(T,5**d-2,f)))
print("irreducible CRT atoms by degree:",[sum(e==d for _,e,_,_ in atoms) for d in range(1,5)],flush=True)

def choices(n,param):
    h = n//2
    pool = []
    for f,d,sq,it in atoms:
        th = powmod(T,h,f)
        # Even: D^2 + param*t^h*D - 1 = 0 mod t*B.
        # Odd:  G^2 + t^h*G + 1/(param*t) = 0 mod A.
        b = th if n&1 else sc(th,param)
        c = sc(it,inv[param]) if n&1 else 4
        discr = sub(divrem(pmul(b,b),f)[1],sc(c,4))
        if discr not in sq or not discr:
            continue
        r = sq[discr]
        pool.append((f,d,sc(sub(r,b),3),sc(sub(sub(0,r),b),3)))
    target = h if n&1 else h-1
    dp = [[1]+[0]*target]
    for _,d,_,_ in pool:
        a = dp[-1]
        dp.append([v+(4*a[j-d] if j>=d else 0) for j,v in enumerate(a)])
    def sample(rng):
        if not dp[-1][target]:
            return None
        m = target
        items = [] if n&1 else [(T,1,1,1)]
        for j in range(len(pool)-1,-1,-1):
            if not m:
                break
            if rng.randrange(dp[j+1][m])>=dp[j][m]:
                items.append(pool[j])
                m -= pool[j][1]
        assert not m
        return items
    return sample

def fiber(items):
    mod = 1
    for f,_,_,_ in items:
        mod = pmul(mod,f)
    base,deltas = 0,[]
    for f,d,u,v in items:
        k = exact(mod,f)
        ik = powmod(divrem(k,f)[1],5**d-2,f)
        def lift(x):
            return pmul(k,divrem(pmul(x,ik),f)[1])
        base = add(base,lift(u))
        if u!=v:
            delta = lift(sub(v,u))
            deltas.append((delta,sub(0,delta)))
    def roots():
        x = base
        yield x
        for i in range(1,1<<len(deltas)):
            j = (i&-i).bit_length()-1
            x = add(x,deltas[j][(i>>(j+1))&1])
            yield x
    return mod,roots()

def decode(a,b,n):
    # Unique full left half-row (A,B) or right half-row (D,C/t).
    w = []
    for j in range(n,0,-1):
        if deg(a)!=j//2 or deg(b)!=(j-1)//2:
            return None
        if j&1:
            d = lc(b)*inv[lc(a)]%5
            b = sub(b,sc(a,d))
        else:
            d = lc(a)*inv[lc(b)]%5
            a = sub(a,sc(b,d)<<4)
        w.append(d)
    assert a==1 and not b
    return w[::-1]

def certify(n,w,z):
    k = 2*n-4
    def step(e,left,d):
        l,r = e
        if left:
            x = (l[0]+d)%5
            l = [x,(r[0]*x-r[2])%5]+[0]*(k-1)
        else:
            r = [(r[0]+d)%5,0]+[0]*(k-1)
        for i in range(2,k+1):
            rhs = r[0]*l[i-2] if i%4>=2 else l[0]*r[i-2]
            if left:
                l[i] = (rhs-r[i])%5
            else:
                r[i] = (rhs-l[i])%5
            assert (l[i]+r[i]-rhs)%5==0
        assert l[1]==l[2] and not r[1]
        return l,r
    zero = ([0]*(k+1),[0]*(k+1))
    e = f = zero
    for i,(a,b) in enumerate(zip(w,z,strict=True)):
        e = step(e,not i%2,a)
        f = step(f,bool(i%2),b)
    assert e==f
    e,vertices = zero,set()
    circuit = w+[(-x)%5 for x in z[::-1]]
    for i,d in enumerate(circuit):
        assert d
        vertices.add((i%2,tuple(e[i%2==0])))
        e = step(e,not i%2,d)
    assert e==zero and len(vertices)==2*n
    return ''.join(map(str,circuit))

def search(n,deadline):
    h = n//2
    lead = 1<<(4*h)
    rng = Random(501104+n)
    sample = {s:choices(n,s) for s in range(1,5)}
    fibers = tested = 0
    seen = set()
    while monotonic()<deadline:
        s = 1+rng.randrange(4)
        items = sample[s](rng)
        if items is None:
            continue
        key = s,tuple(v[0] for v in items)
        if key in seen:
            continue
        seen.add(key)
        mod,roots = fiber(items)
        fibers += 1
        for j,g in enumerate(roots):
            if j%1024==0 and monotonic()>=deadline:
                break
            tested += 1
            if deg(g)!=h-1:
                continue
            if n&1:
                A,B = sc(mod,inv[mod&15]),g|lead
            else:
                assert g&15==1
                A,B = g|(s*lead),mod>>4
            w = decode(A,B,n)
            if w is None:
                continue
            if n&1:
                H = sc(B,s)
                D = exact(1|(pmul(g,H)<<4),A)
                z = decode(D,H,n)
            else:
                H = exact(sub(pmul(A,g),1)>>4,B)
                z = decode(A,H,n)
            assert z is not None
            v = certify(n,w,z)
            print(f"HIT q=5 n={n} k={2*n-4} fibers={fibers} roots={tested} "
                  f"vertices={2*n} final=zero word={v}",flush=True)
            return
    print(f"PARTIAL q=5 n={n} fibers={fibers} roots={tested}; no zero count",flush=True)

start = monotonic()
for n in [31]+list(range(38,81)):
    if monotonic()>=start+258:
        break
    search(n,min(start+258,monotonic()+9))
```
