```python
from collections import Counter
from itertools import combinations
from math import comb

# z=q^{-1}; the reduced numerator is q^N D_R(z,t).
def filling(R):
    X = [(r,c) for r in range(R) for c in range(R-r)]
    W = [(c,R-r-c) if r else (R-1-c,0) for r,c in X]
    P = Counter((0,j) for j in range(len(X)))
    P.subtract(W)
    for i,h in combinations(range(len(X)),2):
        r,c = X[i]
        v,b = X[h]
        s,j = W[i][0]+W[h][0], W[i][1]+W[h][1]
        P[s,j] += 1
        if r==v or (v==r+1 and c<b):
            s -= 1
        elif v==r+1 and c==b:
            s += R-v-b-1
            j -= R-v-b
        P[s,j+1] -= 1
    return {p:a for p,a in P.items() if a}

def closed(R):
    P = Counter((0,j) for j in range(R,comb(R+1,2)))
    for b in range(R-1):
        for a in range(b+1):
            for j in range(R-1-b):
                if a<b:
                    P[a+b+2,j] += 1
                P[a+b,R-a+j] -= 1
    return {p:a for p,a in P.items() if a}

# Prove the identity filling(R)==closed(R) for *all* R using rational
# generating functions in x (which records R), over Q(z,t).
# A cone with independent nonnegative gaps and affine exponents (R,s,j)
# has denominator product (1-x*z^ds*t^dj) when every gap increases R by 1.
den = Counter()
excess = 0
def cone(name,dim,term):
    global den,excess
    base = term(*([0]*dim))
    factors = []
    for i in range(dim):
        g = [int(i==h) for h in range(dim)]
        R,s,j = term(*g)
        assert R-base[0]==1
        factors.append((s-base[1],j-base[2]))
    den |= Counter(factors)
    excess = max(excess,base[0]-dim)

# Filling contributions other than [n]_t:
# -F_R+(1-t)e_2(W) and, for interacting pairs, t times
# the uncorrected weight minus the corrected one.
# F_R=h_{R-1}(1,z,t) is a linear combination of 1^R,z^R,t^R.
# 2 e_2(W)=F_R^2-F_R(z^2,t^2), so these pieces need only simple poles.
for m in [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]:
    den[m] = 1

def same_bottom(c,g,h):
    b = c+1+g
    R = b+1+h
    return R,2*(R-1)-c-b,0

def same_upper(r0,c,g,h):
    r,b = r0+1,c+1+g
    R = r+b+1+h
    return R,c+b,2*(R-r)-c-b

def adjacent(r,c,g,h):
    b = c+1+g
    R = r+b+2+h
    s0,j0 = (c,R-r-c) if r else (R-1-c,0)
    return R,s0+b,j0+(R-r-1-b)

def vertical(r,c,h,correct):
    R = r+c+2+h
    s0,j0 = (c,R-r-c) if r else (R-1-c,0)
    return R,s0+c+correct*h,j0+1+h-correct*(1+h)

cone("same bottom",3,same_bottom)
cone("same upper",4,same_upper)
cone("adjacent bottom",3,lambda c,g,h:adjacent(0,c,g,h))
cone("adjacent upper",4,lambda r,c,g,h:adjacent(r+1,c,g,h))
for fix in (0,1):
    cone("vertical bottom",2,lambda c,h:vertical(0,c,h,fix))
    cone("vertical upper",3,lambda r,c,h:vertical(r+1,c,h,fix))

# On the closed-form side [n]_t-[R]_t has the same [n]_t term,
# and [R]_t needs only the already included simple poles 1,t.
def claimed(a,g,j,h,positive):
    b = a+g+positive
    R = b+2+j+h
    return R,a+b+2*positive,j+(1-positive)*(R-a)

for pos in (0,1):
    cone("closed",4,lambda a,g,j,h:claimed(a,g,j,h,pos))

# Multiplication by this common denominator leaves a polynomial in x
# of degree <= bound. R starts at 1, so the constant coefficient is zero.
bound = sum(den.values())+excess
for R in range(1,bound+1):
    assert filling(R)==closed(R),(R,filling(R),closed(R))
print("All-R identity certificate: common poles ((z degree,t degree),order) =",
      sorted(den.items()),"numerator degree <=",bound,"initial discrepancies all zero.")

# For s>0 the positive j's in D_s(t) precede f(s), and the negative
# j's follow it. Shift D_s(1) to t^f(s); constant offsets were the concern.
for R in range(4,26):
    f = lambda s:R-1-s//2
    P = closed(R)
    for (s,j),v in P.items():
        if s:
            assert (j<f(s) if v>0 else j>=f(s))
    B = Counter()
    for (s,j),v in P.items():
        for h in range(min(j,f(s)),max(j,f(s))):
            B[s,h] += v if j<f(s) else -v
    assert sum(B.values())==0
    assert all(v>=0 if s else v<=0 for (s,j),v in B.items())
    # Baseline t^f(s)D_s(1) is a sum of products of two t-integers:
    # f(0)+f(2u+1)=f(u)+f(u+1).
    expected = Counter()
    for ell in range(3,R+1):
        for u in range(1,ell-1):
            assert f(0)+f(2*u+1)==f(u)+f(u+1)
            for s,v in ((0,1),(u,-1),(u+1,-1),(2*u+1,1)):
                expected[s] += v
    totals = Counter()
    for (s,j),v in P.items(): totals[s] += v
    assert totals==expected
    supplied = sum(v for (s,j),v in B.items() if s and j<=R-2)
    M = comb(R-1,2)
    assert supplied>=comb(R+1,4)
    if R>=8:
        assert comb(R+1,4)>=(R-2)*M
    assert max(j for (s,j),v in B.items() if s and v)>0
    assert all(j<=2*R-4 for (s,j),v in B.items() if s and v)
    assert all(j>=R-1 and -v<=M for (s,j),v in B.items() if not s and v)
    if R<=10:
        print("R, early supply, proved lower bound, upper bound on early demand:",
              R,supplied,comb(R+1,4),(R-2)*M)
```
