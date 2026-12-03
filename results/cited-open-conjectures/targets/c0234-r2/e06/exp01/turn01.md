```python
from functools import lru_cache
from itertools import product

# F4 = {0,1,2=w,3=w+1}, w^2=w+1. Polynomials use two bits per coefficient.
M = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
inv = (None,1,3,2)
X = 4

def deg(p):
    return (p.bit_length()-1)//2

def lc(p):
    return p >> (2*deg(p))

def sc(p,a):
    if a < 2:
        return p if a else 0
    mask = ((1 << (2*(deg(p)+1)))-1)//3
    lo, hi = p & mask, (p >> 1) & mask
    wp = hi | ((lo ^ hi) << 1)
    return wp if a == 2 else wp ^ p

def mul(p,q):
    r = 0
    while q:
        r ^= sc(p,q & 3)
        p <<= 2
        q >>= 2
    return r

def rem(p,q):
    k = deg(q)
    a = inv[lc(q)]
    while p and deg(p) >= k:
        p ^= sc(q,M[a][lc(p)]) << (2*(deg(p)-k))
    return p

def monic(p):
    return sc(p,inv[lc(p)])

def gcd(p,q):
    while q:
        p,q = q,rem(p,q)
    return monic(p)

def rev(p):
    r = 0
    while p:
        r = (r << 2) | (p & 3)
        p >>= 2
    return r

def prodpoly(fs):
    p = 1
    for f in fs:
        p = mul(p,f)
    return p

def factors(F):
    # Berlekamp: binary kernel of h -> h^4+h, then split by its F4 values.
    piv,ker = {},[]
    for j in range(2*deg(F)):
        a = 1 << (j%2)
        col = rem(a << (8*(j//2)),F) ^ (1 << j)
        h = 1 << j
        while col:
            k = col.bit_length()-1
            if k not in piv:
                piv[k] = col,h
                break
            v,g = piv[k]
            col,h = col^v,h^g
        else:
            ker.append(h)
    parts = [F]
    for h in ker:
        out = []
        for f in parts:
            if deg(f) == 1:
                out.append(f)
            else:
                out.extend(g for a in range(4) if (g := gcd(f,h^a)) != 1)
        parts = out
    assert len(ker) == 2*len(parts) and prodpoly(parts) == F
    return sorted(parts)

def norm_solutions(d,delta):
    # e=d-1, x=t^2, v=t^lo V(x). Then V(x)rev(V)(x)=F(x).
    e = d-1
    F = prodpoly([X^1]*(2*e)) ^ (delta << (2*e))
    assert gcd(F,delta << (2*(e-1))) == 1
    fs = factors(F)
    pairs, fixed = [],[]
    for f in fs:
        g = monic(rev(f))
        assert g in fs
        if f == g:
            fixed.append(f)
        elif f < g:
            pairs.append((f,g))
    vs = []
    if not fixed:
        for alloc in product(*pairs):
            V = prodpoly(alloc)
            V = sc(V,V&3)  # unique scalar making the two end coefficients multiply to 1
            assert deg(V) == e and mul(V,rev(V)) == F
            vs.append(V)
    print("norm",d,delta,"reciprocal-pair degrees",[deg(f) for f,g in pairs],
          "self-reciprocal degrees",list(map(deg,fixed)),"allocations",len(vs))
    return vs

@lru_cache(None)
def basis(h):
    # t^h = A(z) + t^-1 C(z)
    if h == 0: return 1,0
    if h == -1: return 0,1
    if h == 1: return X,1
    s = 1 if h>0 else -1
    a,c = basis(h-s)
    b,d = basis(h-2*s)
    return (a << 2)^b,(c << 2)^d

def extract(d,b,delta,V,lo):
    # u+v = A+t^-1 C, where (A,C) is the first column of B.
    A = C = 0
    e = d-1
    for j in range(e+1):
        if j & e == j:
            a,c = basis(b-2*j)
            A ^= a
            C ^= c
        a,c = basis(lo+2*j)
        g = (V >> (2*j)) & 3
        A ^= sc(a,g)
        C ^= sc(c,g)
    if deg(A) != b or deg(C) != b-1 or lc(A) != 1 or lc(C) != 1:
        return
    cs = []
    last = delta
    for r in range(b,1,-1):
        p = A ^ (C << 2)
        if deg(p) != r-2:
            return
        c = lc(p)
        cs.append(c)
        last = M[last][inv[c]]
        A,C = C,sc(p,inv[c])
    if (A,C) == (X,1):
        return tuple(cs+[last])

def trace(cs):
    A,B,C,D = 1,0,0,1
    for c in cs:
        A,B,C,D = (A<<2)^B,sc(A,c),(C<<2)^D,sc(C,c)
    return A^D

@lru_cache(None)
def path(j):
    if j == 0: return 1
    if j == 1: return X
    return (path(j-1)<<2)^path(j-2)

def increments(cs):
    w = [1]
    for c in cs[:-1]:
        w.append(inv[M[c][w[-1]]])
    h = inv[M[cs[-1]][M[w[-1]][w[0]]]]
    return w+[M[x][h if i%2==0 else inv[h]] for i,x in enumerate(w)]

def circuit(cs,k):
    n = len(cs)
    zero = (0,)*(k+1)
    L,R = list(zero),list(zero)
    seen = [set(),set()]
    for j,x in enumerate(increments(cs)):
        side = j%2
        v,other = (R,L) if side else (L,R)
        v[0] ^= x
        for i in range(2,k+1):
            rhs = M[R[0]][L[i-2]] if i%4>=2 else M[L[0]][R[i-2]]
            v[i] = other[i]^rhs
            if i==2 and not side:
                L[1] = L[2]
        assert L[1]==L[2] and R[1]==0
        assert all((L[i]^R[i]) == (M[R[0]][L[i-2]] if i%4>=2 else M[L[0]][R[i-2]])
                   for i in range(2,k+1))
        seen[side].add(tuple(v))
    assert tuple(L)==tuple(R)==zero and list(map(len,seen))==[n,n]
    return n,n

def digits(xs):
    return ''.join(map(str,xs))

for d in (4,6,8,10,12,14):
    target = d+15
    norms = {a:norm_solutions(d,a) for a in (1,2,3)}
    counts,pc = [],[]
    witness = None
    for b in range(d+1,(5 if d==4 else target)+1):
        hits = set()
        for delta,vs in norms.items():
            for V in vs:
                # A+t^-1 C and u have parity b and support in [-b,b].
                for lo in range(-b,b-2*(d-1)+1,2):
                    cs = extract(d,b,delta,V,lo)
                    if cs is None:
                        continue
                    for m in (1,2):
                        assert trace(cs+(1,)*m) == path(b+m-d) << (2*d)
                    hits.add(cs)
        if d==4:
            assert (2,1,2,2,3) in hits
        prim = sorted(w for w in hits if w[0]!=1 and w[-1]!=1)
        counts.append(len(hits))
        pc.append(len(prim))
        for w in sorted(hits):
            full = w+(1,)*(target-b)
            assert trace(full) == 1 << (2*target)
            for k in (2*target-5,2*target-4):
                circuit(full,k)
        if hits and witness is None:
            word = (prim or sorted(hits))[0]
            full = word+(1,)*(target-b)
            witness = (b,digits(word),digits(increments(full)),
                       [hex(trace(word+(1,)*m)) for m in (1,2)])
    print("RESULT d",d,"target",target,"counts by increasing width",counts,
          "nonunit-endpoint counts",pc,"first witness (b,block,increments,two packed traces)",witness,flush=True)
```
