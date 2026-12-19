```python
from collections import defaultdict
from functools import cache
from math import comb

def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p

def addto(p, q, d=0, c=1):
    if len(p) < len(q) + d:
        p.extend([0] * (len(q) + d - len(p)))
    for i, a in enumerate(q, d):
        p[i] += c * a

def mul(p, q):
    out = []
    for i, a in enumerate(p):
        if a:
            addto(out, q, i, a)
    return trim(out)

def qint_mul(p, n):
    out, window = [], 0
    for i in range(len(p) + n - 1):
        if i < len(p):
            window += p[i]
        if i >= n:
            window -= p[i-n]
        out.append(window)
    return out

def exact_div(p, q):
    rem = p[:]
    ans = [0] * (len(p) - len(q) + 1)
    for i in reversed(range(len(ans))):
        ans[i], residue = divmod(rem[i+len(q)-1], q[-1])
        assert residue == 0, ("nonintegral quotient", i, residue)
        for j, a in enumerate(q):
            rem[i+j] -= ans[i] * a
    assert not any(rem), ("polynomial remainder", rem[:len(q)])
    return trim(ans)

# Keys (a,b,d) denote x1^a x2^b x3^(-a-b) z^d.
def laurent_mul(f, g):
    out = defaultdict(int)
    for (a,b,d), u in f.items():
        for (i,j,e), v in g.items():
            out[a+i,b+j,d+e] += u*v
    return {m:c for m,c in out.items() if c}

roots = [(1,-1),(-1,1),(1,0),(-1,0),(0,1),(0,-1)]
H = {(0,0,0): 1}
L = {(a,b,0): 1 for a,b in roots}
for a,b in roots:
    for d in (0,1):
        H = laurent_mul(H, {(0,0,0):1, (a,b,d):-1})
HL = laurent_mul(H,L)
def ct(f):
    return trim([f.get((0,0,d),0) for d in range(7)])
h, r, u = ct(H), ct(HL), ct(laurent_mul(HL,L))
den = mul(h,u)
addto(den,mul(r,r),c=-1)
trim(den)
assert h == [6*a for a in mul([1]*3,[1]*5)]
print("ascending coefficients: h,r,CT(HL^2),Gram determinant =", h,r,u,den)

def experiment(s):
    # Positive Kronecker packing only for the branching calculation.
    # Each weight polynomial has coefficient sum <= (s+1)*2^(4s).
    width = (4*s + (s+1).bit_length() + 8)//8
    bits = 8*width

    @cache
    def G(n,j):
        if not 0 <= j <= n:
            return 0
        if j > n-j:
            return G(n,n-j)
        if j == 0:
            return 1
        return G(n-1,j) + (G(n-1,j-1) << (bits*(n-j)))

    @cache
    def weight(a,b,c):
        if c < 0 or a > 2*s:
            return []
        packed = mass = 0
        for v in range(s+1):
            U = a+b-v
            if s <= U <= 2*s and v <= a <= U:
                packed += G(s,U-s)*G(s,v)*G(U-v,a-v)
                mass += comb(s,U-s)*comb(s,v)*comb(U-v,a-v)
        assert mass < (1 << bits)
        raw = packed.to_bytes((packed.bit_length()+7)//8, "little")
        p = [int.from_bytes(raw[i:i+width],"little")
             for i in range(0,len(raw),width)]
        assert sum(p) == mass
        return p

    def moment(kernel):
        orbits = defaultdict(int)
        for (i,j,d), coeff in kernel.items():
            abc = tuple(sorted((s-i,s-j,s+i+j), reverse=True))
            orbits[abc,d] += coeff
        p = []
        for (abc,d), coeff in orbits.items():
            if coeff:
                addto(p,weight(*abc),d,coeff)
        return trim(p)

    M0, M1 = moment(H), moment(HL)
    S, T = mul(h,M1), mul(r,M0)
    N = S[:]
    addto(N,T,c=-1)
    trim(N)

    lam = (3,)*(s-1) + (2,1)
    heights = (s+1,s,s-1)
    num = N[:]
    for i,row in enumerate(lam,1):
        for j in range(1,row+1):
            num = qint_mul(num,2*(row-j) + heights[j-1]-i+1)
    A = exact_div(num,den)
    assert mul(den,A) == num
    if s == 1:  # lambda=mu=(2,1): diagonal is the normalized hook product
        assert A == [1,1,1,1]

    def at(p,d):
        return p[d] if 0 <= d < len(p) else 0
    D = len(A)-1
    lo = next(i for i,c in enumerate(A) if c)
    neg = [(i,c) for i,c in enumerate(A) if c < 0]
    print("s, support endpoints, interior zeros, negatives, low/high triples:",
          s,(lo,D),A[lo:].count(0),len(neg),A[lo:lo+3],A[-3:][::-1],
          flush=True)
    if s in (2,5,12,24,40,48):
        top = max(len(S),len(T))-1
        print("  degree,h*CT(HLX),r*CT(HX),difference at offsets s,2s:",
              [(d,at(S,d),at(T,d),at(N,d)) for d in (top-s,top-2*s)],
              "raw negative count:",sum(c<0 for c in N), flush=True)
    if neg:
        print("CANDIDATE lambda'=",heights,"mu'=",(2*s,s),"k=2",
              "first negative (degree,coefficient)=",neg[0],flush=True)
    G.cache_clear()
    weight.cache_clear()
    return len(A), sum(c>0 for c in A), len(neg)

totals = [0,0,0]
for s in [*range(1,25),28,32,36,40,48]:
    stats = experiment(s)
    totals = [a+b for a,b in zip(totals,stats)]
    if stats[-1]:
        break
print("total coefficients from degree zero, positive, negative:",totals)
```
