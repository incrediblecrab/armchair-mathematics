```python
from random import Random
from time import monotonic

# F4 polynomial coefficients occupy consecutive two-bit slots, low degree first.
mask = ((1 << 1024)-1)//3
def sc(x,c):
    if c < 2:
        return x if c else 0
    y = ((x & mask) << 1) ^ (((x >> 1) & mask)*3)
    return y if c == 2 else x^y

inv = (0,1,3,2)
def deg(x):
    return (x.bit_length()-1)//2
def lc(x):
    return x >> (2*deg(x))
def pmul(x,y):
    z = 0
    while y:
        z ^= sc(x,y&3)
        x <<= 2
        y >>= 2
    return z
def quot(x,y):
    assert y
    z = 0
    while x and deg(x)>=deg(y):
        j = 2*(deg(x)-deg(y))
        c = sc(lc(x),inv[lc(y)])
        z |= c << j
        x ^= sc(y,c) << j
    assert x == 0
    return z

# Row indexing of each half-walk, identical recurrence but independent rows:
# L-start uses (A,B); R-start uses (D,C/t). There is at most one word
# per full row, since its last increment is determined by leading coefficients.
def row(w):
    a,b = 1,0
    for i,c in enumerate(w):
        if i&1:
            a ^= sc(b,c)<<2
        else:
            b ^= sc(a,c)
    return a,b
def decode(a,b,n):
    out = []
    for j in range(n,0,-1):
        if deg(a)!=j//2 or deg(b)!=(j-1)//2:
            return None
        if j&1:
            c = sc(lc(b),inv[lc(a)])
            b ^= sc(a,c)
        else:
            c = sc(lc(a),inv[lc(b)])
            a ^= sc(b,c)<<2
        out.append(c)
    assert (a,b)==(1,0)
    return out[::-1]

# Solve a GF(2)-linear equation in the h unknown F4 coefficients of G.
# Even n=2h:   G^2 + b*t^h*G = 1 (mod t*B), where G=D.
# Odd n=2h+1:  t*G^2 + t^(h+1)*G = 1/s (mod A), where B=G+t^h.
# Enumerating the solution fiber gives determinant-compatible half-row pairs.
def precompute(mod,h):
    mod = sc(mod,inv[lc(mod)])
    assert deg(mod)==h
    high = 2*h
    pw = [1]
    for _ in range(2*h+1):
        x = pw[-1]<<2
        pw.append(x ^ sc(mod,x>>high))
    return pw

def solver(pw,h,b,offset):
    piv = {}
    kernel = []
    for i in range(h):
        x = pw[2*i+offset]
        y = sc(pw[h+i+offset],b)
        for j,v in enumerate((x^y, sc(x,3)^sc(y,2))):
            u = 1 << (2*i+j)
            while v:
                m = v.bit_length()
                if m not in piv:
                    piv[m] = v,u
                    break
                r,s = piv[m]
                v ^= r
                u ^= s
            if not v:
                kernel.append(u)
    def solutions(t):
        u = 0
        while t:
            v = piv.get(t.bit_length())
            if v is None:
                return
            t ^= v[0]
            u ^= v[1]
        yield u
        # All members are valid indices; sampling a prefix is positive-only.
        for i in range(1,1<<min(12,len(kernel))):
            u ^= kernel[(i & -i).bit_length()-1]
            yield u
    return solutions

def candidate_rows(n,mod):
    h = n//2
    lead = 1 << (2*h)
    pw = precompute(mod,h)
    if n&1:
        A = sc(mod,inv[mod&3])
        sol = solver(pw,h,1,1)
        for s in (1,2,3):
            for G in sol(inv[s]):
                if deg(G)!=h-1:
                    continue
                B = G^lead
                w = decode(A,B,n)
                if w is not None:
                    S = sc(B,s)
                    D = quot(1^(pmul(G,S)<<2),A)
                    yield w,decode(D,S,n)
    else:
        B = mod>>2
        for b in (1,2,3):
            for D in solver(pw,h,b,0)(1):
                if deg(D)!=h-1 or (D&3)!=1:
                    continue
                A = D^(b*lead)
                w = decode(A,B,n)
                if w is not None:
                    H = quot((pmul(A,D)^1)>>2,B)
                    yield w,decode(A,H,n)

def move(edge,left,d):
    l,r = edge
    k = len(l)-1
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
        assert l[i]^r[i] == rhs
    assert l[1]==l[2] and r[1]==0
    return l,r

def certify(n,w,z):
    k = 2*n-4
    assert z is not None
    zero = ([0]*(k+1),[0]*(k+1))
    def walk(word,first):
        e = zero
        for i,d in enumerate(word):
            e = move(e,first!=bool(i&1),d)
        return e
    assert walk(w,True)==walk(z,False)
    v = w+z[::-1]
    e,vertices = zero,set()
    for i,d in enumerate(v):
        assert d in (1,2,3)
        left = not i&1
        vertices.add((left,tuple(e[1] if left else e[0])))
        e = move(e,left,d)
    assert e==zero and len(vertices)==2*n
    return ''.join(map(str,v))

def moduli(n,rng):
    h = n//2
    seen = set()
    for i in range(10**7):
        if i%4==3:
            m = (1<<(2*h)) | rng.getrandbits(2*h)
            if n&1:
                m |= 1
            else:
                m &= ~3
        else:
            w = [1]*(n-1)
            if i:
                d = 1+((i//3)%max(2,n//3))
                for j in rng.sample(range(n-1),d):
                    w[j] = rng.randrange(2,4)
            a,b = row(w)
            m = a if n&1 else b<<2
            m = sc(m,inv[lc(m)])
        if m not in seen:
            seen.add(m)
            yield m

start = monotonic()
for n in range(24,81):
    rng = Random(400400+n)
    cutoff = min(start+260,monotonic()+7)
    found = False
    for j,m in enumerate(moduli(n,rng),1):
        for w,z in candidate_rows(n,m):
            v = certify(n,w,z)
            print(f"HIT q=4 n={n} k={2*n-4} modulus_index={j} "
                  f"vertices={2*n} final=zero word={v}",flush=True)
            found = True
            break
        if found or monotonic()>=cutoff:
            break
    if not found:
        print(f"PARTIAL q=4 n={n} moduli={j}; no emptiness certificate",flush=True)
    if monotonic()>=start+260:
        break
```
