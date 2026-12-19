```python
from collections import Counter
from functools import lru_cache

def bits(f):
    while f:
        b = f & -f
        yield b.bit_length()-1
        f -= b

def mul(a,b):
    v = 0
    for j in bits(b):
        v ^= a << j
    return v

def rem(a,b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def gcd(a,b):
    while b:
        a,b = b,rem(a,b)
    return a

@lru_cache(None)
def dil(a,s):
    return sum(1 << (i*s) for i in bits(a))

def rev(a,n):
    return int(f"{a:0{n}b}"[::-1],2)

ODD = sum(1 << i for i in range(1,401,2))
@lru_cache(None)
def oddpart(a):
    g = gcd(a,(a & ODD)>>1)
    q = 0
    while a:
        j = a.bit_length()-g.bit_length()
        q |= 1 << j
        a ^= g << j
    return q

# Pull a square class back under t -> t^3. At t=0 the substitution
# is ramified: oddpart(t^3)=t, NOT t^3. Independently check this
# implementation before using the filter on extreme-column cofactors.
def pull(h):
    e = int(not h&1)
    h >>= e
    if any(i%3 for i in bits(h)):
        return 0
    return sum(1 << (i//3+e) for i in bits(h))

for K in range(1,4096):
    assert pull(oddpart(dil(K,3))) == oddpart(K)
print("ramification control: K=t, old class",dil(oddpart(2),3),
      "correct class",oddpart(dil(2,3)),flush=True)

# Recompute the middle Q spaces from scratch. No extreme-z row choices,
# horizontal extreme-z filters, or derivative prefilters are used.
# If L,J are the normalized low-x and reflected high-x middle columns,
# L=r(t^3)Q and J=u(t^3)Q. The forbidden z=1 and the primitive
# horizontal directions (11,0,j) are imposed directly.
def qspace(W,u,r):
    U,R = dil(u,3),dil(r,3)
    p = mul(U,R)
    nq = W+2-max(U.bit_length(),R.bit_length())
    mask = (1<<nq)-1
    basis = {}
    def add(v):
        while v:
            i = v.bit_length()-1
            if i not in basis:
                basis[i]=v
                return
            v ^= basis[i]
    def coeff(f,t):
        l = f.bit_length()
        a = rev(f,l)
        s = t-l+1
        return (a<<s if s>=0 else a>>-s) & mask
    add(coeff(R,(W+1)//2))
    add(coeff(U,(W-1)//2))
    # p Q^2 = (p_even Q)^2 + t(p_odd Q)^2. All powers not
    # congruent to W modulo 11 must have zero coefficient.
    for e in (0,1):
        pe = sum(1<<(i//2) for i in bits(p) if i%2==e)
        if not pe:
            continue
        l = pe.bit_length()
        a = rev(pe,l)
        for t in range(nq+l-1):
            if (2*t+e-W)%11:
                s = t-l+1
                add((a<<s if s>=0 else a>>-s)&mask)
                if len(basis)==nq:
                    return []
    span=[0]
    for j in range(nq):
        if j in basis:
            continue
        v=1<<j
        for i,row in sorted(basis.items()):
            v |= ((v&row).bit_count()%2)<<i
        span += [v^w for w in span]
    for q in span[1:]:
        assert not (mul(R,q) >> ((W+1)//2) & 1)
        assert not (mul(U,q) >> ((W-1)//2) & 1)
        assert all((i-W)%11==0 for i in bits(mul(p,dil(q,2))))
    return span[1:]

for k in (5,9,10,11):
    n,W=2*k+2,6*k+5
    cap=(n-1)//3
    # Swapping u,r amounts to swapping A,B and reflecting M, but this
    # does not preserve the omitted middle coordinate. Test both orders.
    counts=Counter()
    reciprocal=[]
    cases=[]
    for u in range(1,2<<cap):
        for r in range(1,2<<cap):
            if u==r or gcd(u,r)!=1:
                continue
            qs=qspace(W,u,r)
            if not qs:
                continue
            counts["Q ratios"]+=1
            d=max(u.bit_length(),r.bit_length())-1
            if (u.bit_count()==1 and r.bit_count()==1):
                counts["monomial translation ratios"]+=1
                continue
            if u&1 and r&1 and r==rev(u,d+1) and u.bit_length()==r.bit_length():
                reciprocal.append((u,r,len(qs)))
            classes={pull(oddpart(q)) for q in qs}-{0}
            if not classes:
                continue
            sizes=[0,0]
            for m in range(d,(n-1)//2+1):
                for h in classes:
                    # K=h V^2, T=K f^2, G0=K u, rev(G1)=K r.
                    nv=(n-1-2*m-d-(h.bit_length()-1))//2+1
                    if nv<=0:
                        continue
                    size=((1<<nv)-1)*((1<<(m-d+1))-1)
                    sizes[0]+=size
                    if not h&1:
                        sizes[1]+=size
            if sizes[0]:
                cases.append((u,r,len(qs),*sizes))
    print("k",k,"ratio counts",dict(counts),
          "possible x-degree-zero nonmonomial ratios",reciprocal,
          "x-degree-one ratios",len(cases),
          "raw (u,r,m,f,K)",sum(c[3] for c in cases),
          "including odd valuation K",sum(c[4] for c in cases),flush=True)
    print("ratio census (u,r,#Q,#raw,#odd valuation)",cases,flush=True)
```
