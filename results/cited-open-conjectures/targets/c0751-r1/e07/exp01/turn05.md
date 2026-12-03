```python
from collections import Counter
from functools import lru_cache

def bits(p):
    while p:
        b = p & -p
        yield b.bit_length()-1
        p -= b

def mul(a,b):
    v=0
    for i in bits(b):
        v ^= a<<i
    return v

def rem(a,b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def gcd(a,b):
    while b:
        a,b=b,rem(a,b)
    return a

def rev(a,n):
    return int(f"{a:0{n}b}"[::-1],2)

def dil(a,s):
    return sum(1<<(s*i) for i in bits(a))

def rank(rows):
    basis={}
    for v in rows:
        while v:
            i=v.bit_length()-1
            if i not in basis:
                basis[i]=v
                break
            v ^= basis[i]
    return len(basis)

# A and B are the -L and R masks on the same 4-by-n index grid.
# Use the extreme-X equations this time. Subscripts 0,3 refer to x
# columns; tilde reverses a column in all n z positions.
# A0=T*u^3, B0=T*u*r^2, tilde(A3)=T*r^3, tilde(B3)=T*u^2*r.
# Indeed A0/B0=(u/r)^2 in lowest terms; tilde(B3)^2=A0*B0
# and tilde(A3)*A0=tilde(B3)*B0. Coprimality gives the formulas.
# For the lower-x middle column L and the z-reversed upper-x column J,
# A0(t^3)L(t^2)=B0(t^3)J(t^2), so L=r(t^3)Q, J=u(t^3)Q.
# Primitive horizontal directions (11,0,j) force LJ to have support
# only at exponents W mod 11 (middle coordinates have physical step 2).
# The resulting equations are LINEAR in Q because Q enters LJ squared.

@lru_cache(None)
def middle_nullity(W,u,r):
    U,R=dil(u,3),dil(r,3)
    p=mul(U,R)
    nq=W+2-max(U.bit_length(),R.bit_length())
    if nq<=0:
        return 0
    # Residues mod 11 in the odd and even exponent parts of p Q^2
    # must agree after accounting for the one-step exponent shift.
    # This optional prefilter uses the logarithmic derivative:
    # stripping a monomial, squarefree odd-multiplicity factors of
    # any polynomial in t^11 are themselves a polynomial in t^11.
    p0=p//(p&-p)
    def odd_kernel(f):
        if f==1:
            return 1
        der=(f & sum(1<<j for j in range(1,f.bit_length(),2)))>>1
        g=gcd(f,der)
        h=f
        q=0
        while h.bit_length()>=g.bit_length():
            i=h.bit_length()-g.bit_length()
            q |= 1<<i
            h ^= g<<i
        assert h==0
        # f/g retains exactly one copy of each factor of odd multiplicity.
        return q
    if any(i%11 for i in bits(odd_kernel(p0))):
        return 0
    rows=[0]*(2*W+1)
    for i in bits(p):
        for j in range(nq):
            rows[i+2*j] |= 1<<j
    eq=[a for i,a in enumerate(rows) if (i-W)%11]
    # None of the surviving extreme-z middle rows contains x=+-11.
    for f,omit in ((R,(W+1)//2),(U,(W-1)//2)):
        for t in (0,omit,W):
            eq.append(sum(1<<(t-i) for i in bits(f) if 0<=t-i<nq))
    return nq-rank(eq)

for k in (5,9,10,11):
    n,W=2*k+2,6*k+5
    ends=[(1,4,1,4),(8,2,8,2)]
    if k in (5,10):
        ends += [(a,a,rev(a,4),rev(a,4)) for a in range(1,16)]
    sigs={}
    for e in ends:
        a,b,c,d=e
        lo=(a&1,b&1,c>>3,d>>3)
        hi=(c&1,d&1,a>>3,b>>3)
        sigs.setdefault((lo,hi),[]).append(e)
    pairs=Counter()
    choices=Counter()
    examples=[]
    cap=(n-1)//3
    for u in range(1,2<<(cap)):
        for r in range(1,2<<(cap)):
            if u==r or gcd(u,r)!=1:
                continue
            u2,r2=dil(u,2),dil(r,2)
            fs=(mul(u,u2),mul(u,r2),mul(r,r2),mul(r,u2))
            nt=n+1-max(f.bit_length() for f in fs)
            eligible=[]
            for low in (0,1):
                for high in (0,1):
                    if nt<=2 and not (low or high): continue
                    if nt==1 and low!=high: continue
                    sl=tuple(low*(f&1) for f in fs)
                    sh=tuple(high*int(f.bit_length()+nt-2==n-1) for f in fs)
                    for e in sigs.get((sl,sh),[]):
                        ct=(1<<max(nt-2,0))-int(nt>2 and not (low or high))
                        eligible.append((e,ct))
            if not eligible: continue
            d=middle_nullity(W,u,r)
            if not d: continue
            for e in set(e for e,ct in eligible):
                pairs[e]+=1
            for e,ct in eligible:
                choices[e]+=ct*((1<<d)-1)
            if len(examples)<12:
                examples.append((hex(u),hex(r),d,eligible[:2]))
    print("k",k,"unequal reduced ratios by extreme-z tuple",sorted(pairs.items()))
    print("count (ratio,T,Q) by tuple",sorted(choices.items()))
    print("sample ratios and middle dimensions",examples,flush=True)
    # Omitted case u=r=1 gives A0=B0 and A3=B3. The odd-x
    # coefficients at degrees 1 and 5 of AB give A1=B1 and A2=B2.
    # Thus A=B, E=A(M+M*). Since E has widths <=11,W, while A
    # has widths 9,W-2, M+M* has widths <=2 on both axes. It is
    # reciprocal and both coordinates of M omit +1. Its only possible
    # support is therefore {(-1,-1),(1,1)}, or empty. In either case
    # x-z on the full set has symmetric support containing zero (apex),
    # and hence has odd cardinality.
```
