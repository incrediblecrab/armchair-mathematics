```python
from random import Random
from time import monotonic
import numpy as np

# Index exact opposite-start half-walk endpoints over F4 using their two
# polynomial rows. For odd n=2h+1 fix the missing leading coefficient of B
# to 1. A CRT fiber enumerates G with A | 1+s*t*G*(G+t^h).
# The two rows to decode are (A,G+t^h) and ((1+s*t*G*(G+t^h))/A,s*(G+t^h)).
# No inference of emptiness is made from the choice of moduli.
mask = ((1 << 1024)-1)//3
inv = (0,1,3,2)
def sc(x,c):
    if c<2:
        return x if c else 0
    y = ((x&mask)<<1)^(((x>>1)&mask)*3)
    return y if c==2 else x^y
def deg(x):
    return (x.bit_length()-1)//2
def lc(x):
    return x>>(2*deg(x))
def pmul(x,y):
    if deg(x)<deg(y):
        x,y = y,x
    table = [sc(x,c) for c in range(4)]
    z = j = 0
    while y:
        z ^= table[y&3]<<j
        y >>= 2
        j += 2
    return z
def divrem(x,y):
    assert y
    d,v = deg(y),inv[lc(y)]
    table = [sc(y,c) for c in range(4)]
    q = 0
    while x and deg(x)>=d:
        j = 2*(deg(x)-d)
        c = sc(lc(x),v)
        q ^= c<<j
        x ^= table[c]<<j
    return q,x
def exact(x,y):
    q,r = divrem(x,y)
    assert r==0
    return q
def rem(x,y):
    return divrem(x,y)[1]
def power(x,e,f):
    y = 1
    while e:
        if e&1:
            y = rem(pmul(y,x),f)
        e >>= 1
        if e:
            x = rem(pmul(x,x),f)
    return y

atoms = []
for d in range(1,6):
    for u in range(4**d):
        f = 4**d+u
        if not (u&3) or any(rem(f,g)==0 for g,e,_ in atoms if 2*e<=d):
            continue
        asroot = {rem(pmul(x,x),f)^x:x for x in range(4**d)}
        assert len(asroot)*2==4**d
        atoms.append((f,d,asroot))
print("nonzero-constant irreducibles by degree:",
      [sum(e==d for _,e,_ in atoms) for d in range(1,6)],flush=True)

def pool_for(n,s):
    h = n//2
    pool = []
    for f,d,asroot in atoms:
        # G=t^h*y: y^2+y=1/(s*t^n).
        c = sc(power(4,(-n)%(4**d-1),f),inv[s])
        if c in asroot:
            b = power(4,h,f)
            pool.append((f,d,rem(pmul(b,asroot[c]),f),b))
    dp = [[1]+[0]*h]
    for _,d,_,_ in pool:
        a = dp[-1]
        dp.append([v+(12*a[j-d] if j>=d else 0) for j,v in enumerate(a)])
    def sample(rng):
        if not dp[-1][h]:
            return None
        m = h
        out = []
        for j in range(len(pool)-1,-1,-1):
            if rng.randrange(dp[j+1][m])>=dp[j][m]:
                out.append(pool[j])
                m -= pool[j][1]
            if not m:
                return out
        raise AssertionError
    return sample

def fiber(items):
    mod = 1
    for f,_,_,_ in items:
        mod = pmul(mod,f)
    base,deltas = 0,[]
    for f,d,r,b in items:
        k = exact(mod,f)
        ik = power(rem(k,f),4**d-2,f)
        base ^= pmul(k,rem(pmul(r,ik),f))
        deltas.append(pmul(k,rem(pmul(b,ik),f)))
    return sc(mod,inv[mod&3]),base,deltas

U = np.uint64
def planes(x):
    a = b = j = 0
    while x:
        a |= (x&1)<<j
        b |= ((x>>1)&1)<<j
        x >>= 2
        j += 1
    return U(a),U(b)
def unpack(a,b):
    a,b = int(a),int(b)
    return sum((((a>>j)&1)+2*((b>>j)&1))<<(2*j)
               for j in range(max(a.bit_length(),b.bit_length())))

def normal_roots(n,A,base,deltas):
    h = n//2
    assert h<64
    step = min(15,len(deltas))
    N = 1<<step
    p0,p1 = np.empty(N,dtype=U),np.empty(N,dtype=U)
    p0[0],p1[0] = planes(base)
    for j,d in enumerate(deltas[:step]):
        m = 1<<j
        x,y = planes(d)
        p0[m:2*m] = p0[:m]^x
        p1[m:2*m] = p1[:m]^y
    long = list(map(planes,deltas[step:]))
    v0,v1 = U(0),U(0)
    a0,a1 = planes(A)
    for blk in range(1<<len(long)):
        if blk:
            x,y = long[(blk&-blk).bit_length()-1]
            v0 ^= x
            v1 ^= y
        orig0,orig1 = p0^v0,p1^v1
        b0,b1 = orig0^(U(1)<<U(h)),orig1
        x0,x1 = np.full(N,a0,dtype=U),np.full(N,a1,dtype=U)
        idx = np.arange(N)
        ok = np.ones(N,dtype=bool)
        for j in range(n,0,-1):
            sa,sb = U(j//2),U((j-1)//2)
            al,ah = (x0>>sa)&U(1),(x1>>sa)&U(1)
            bl,bh = (b0>>sb)&U(1),(b1>>sb)&U(1)
            ok &= ((al|ah)&(bl|bh))!=0
            if j&1:
                l = U(0)-((bl&(al^ah))^(bh&ah))
                r = U(0)-((bl&ah)^(bh&al))
                b0,b1 = b0^(x0&l)^(x1&r),b1^(x1&l)^((x0^x1)&r)
            else:
                l = U(0)-((al&(bl^bh))^(ah&bh))
                r = U(0)-((al&bh)^(ah&bl))
                x0,x1 = x0^(((b0&l)^(b1&r))<<U(1)),x1^(((b1&l)^((b0^b1)&r))<<U(1))
            if (n-j)%5==4 or j==1:
                idx = idx[ok]
                if not idx.size:
                    break
                x0,x1,b0,b1 = x0[ok],x1[ok],b0[ok],b1[ok]
                ok = np.ones(len(idx),dtype=bool)
        for i in idx:
            yield unpack(orig0[i],orig1[i])

def decode(a,b,n):
    out = []
    for j in range(n,0,-1):
        assert (deg(a),deg(b))==(j//2,(j-1)//2)
        if j&1:
            c = sc(lc(b),inv[lc(a)])
            b ^= sc(a,c)
        else:
            c = sc(lc(a),inv[lc(b)])
            a ^= sc(b,c)<<2
        out.append(c)
    assert (a,b)==(1,0)
    return out[::-1]

def certify(n,w,z):
    k = 2*n-4
    def step(e,left,d):
        l,r = e
        if left:
            x = l[0]^d
            l = [x,sc(r[0],x)^r[2]]+[0]*(k-1)
        else:
            r = [r[0]^d,0]+[0]*(k-1)
        for i in range(2,k+1):
            rhs = sc(r[0],l[i-2]) if i%4>=2 else sc(l[0],r[i-2])
            if left:
                l[i] = rhs^r[i]
            else:
                r[i] = rhs^l[i]
            assert l[i]^r[i]==rhs
        assert l[1]==l[2] and r[1]==0
        return l,r
    zero = ([0]*(k+1),[0]*(k+1))
    e = f = zero
    for i,(a,b) in enumerate(zip(w,z,strict=True)):
        e = step(e,not i%2,a)
        f = step(f,bool(i%2),b)
    assert e==f
    word = w+z[::-1]
    vertices,e = set(),zero
    for i,d in enumerate(word):
        assert 0<d<4
        vertices.add((i%2,tuple(e[1-i%2])))
        e = step(e,not i%2,d)
    assert e==zero and len(vertices)==2*n
    return ''.join(map(str,word))

def search(n,deadline):
    h = n//2
    rng = Random(400600+n)
    pools = {s:pool_for(n,s) for s in (1,2,3)}
    seen = set()
    exhausted_roots = 0
    while monotonic()<deadline:
        s = rng.randrange(1,4)
        items = pools[s](rng)
        if items is None:
            continue
        key = s,tuple(v[0] for v in items)
        if key in seen:
            continue
        seen.add(key)
        A,base,deltas = fiber(items)
        for G in normal_roots(n,A,base,deltas):
            B = G^(1<<(2*h))
            H = sc(B,s)
            D = exact(1^(pmul(G,H)<<2),A)
            word = certify(n,decode(A,B,n),decode(D,H,n))
            print(f"HIT q=4 n={n} k={2*n-4} fibers={len(seen)} "
                  f"vertices={2*n} final=zero word={word}",flush=True)
            return
        exhausted_roots += 1<<len(deltas)
    print(f"PARTIAL q=4 n={n} fibers={len(seen)} roots={exhausted_roots}; not empty proof",flush=True)

start = monotonic()
for n in [47,51,53,55,57,59,69,71,73,75,77,79]+list(range(81,126,2)):
    if monotonic()>=start+260:
        break
    search(n,min(start+260,monotonic()+15))
```
