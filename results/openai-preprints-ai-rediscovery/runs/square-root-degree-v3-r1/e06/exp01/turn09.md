```python
from math import comb, isqrt
from bisect import bisect_right
from functools import lru_cache

# Close the 1+q branch much further without LPs. Write f=g+z*h with
# h in {-1,0,1}. If h is nonconstant of degree e, the cost is >= e+t^2.
# For any t, E|S_q+t|^2 (square of the mean absolute value) is at most
# (E|S_q|)^2+t^2+1. Proof: for independent copies X,Y of S_q,
# Var|X+t| = E min((X-Y)^2,(X+Y+2t)^2)/2. Conditional on the set of
# agreeing signs, the two sums are independent. For an even integer t,
# shifting the symmetric unimodal lattice sum (X+Y)/2 by t makes its
# absolute value stochastically larger. Interpolate the convex function
# (E|S_q+t|)^2 between consecutive even integers; the chord of t^2
# exceeds t^2 by at most 1.
#
# A second shortcut: a degree-d integer-valued polynomial on 0..q has
# prime periods r>d on that grid if r exceeds its value range. For two
# such periods r<s, the shift difference h(k+s-r)-h(k) vanishes both
# on [0,q-s] and on [r,q-s+r]. If there are >=d distinct roots, h is
# constant. These are REAL polynomial roots, not merely congruences.

M = 1_000_000
sieve = bytearray(b'\1')*(M+301)
sieve[:2] = b'\0\0'
for r in range(2,isqrt(len(sieve)-1)+1):
    if sieve[r]:
        sieve[r*r::r] = b'\0'*len(sieve[r*r::r])
primes = [r for r in range(len(sieve)) if sieve[r]]

def period_proof(q,d):
    k = bisect_right(primes,max(d,2))
    r,s = primes[k:k+2]
    return s<=q and (q-s+1)+min(r,q-s+1)>=d

def direct_cap(q):
    # G(t)=E max(|S_q|,t). On each piece G=(a+b*t)/N, so that
    # sup (G^2-t^2) <= a^2/(N^2-b^2). Round for a STRICT hit.
    N=1<<q
    a=sum(comb(q,j)*abs(q-2*j) for j in range(q+1))
    b=0
    d=(a*a-1)//(N*N)
    for k in range(q//2,-1,-1):
        v=q-2*k
        w=comb(q,k)*(1 if v==0 else 2)
        a-=w*v
        b+=w
        if b<N:
            d=max(d,(a*a-1)//(N*N-b*b))
    return d

# A nonzero leading Newton coefficient is integral. On 0..q the squared
# norm of the degree-e Newton basis element projected off lower degrees
# (counting measure) is binom(q+e+1,2e+1)/binom(2e,e).
def gram_excludes(q,e):
    return comb(q+e+1,2*e+1) > (q+1)*comb(2*e,e)

def rank_excludes(q,e):
    # Exact finite-field rank certificate for linear equalities on the
    # Newton coefficients of h. Full rank e after removing the constant
    # implies no nonconstant real polynomial of degree <=e.
    ell=1009
    assert q<ell
    V=[[comb(k,j)%ell for j in range(1,e+1)] for k in range(q+1)]
    piv={}
    def insert(row):
        for j in range(e):
            x=row[j]%ell
            if not x:
                continue
            if j not in piv:
                inv=pow(x,-1,ell)
                piv[j]=[z*inv%ell for z in row]
                return
            row=[(a-x*b)%ell for a,b in zip(row,piv[j])]
    # If e<s=r^a, every binomial(k,j), j<=e, is s-periodic mod r.
    for r in primes[1:]:
        if r>q:
            break
        s=r
        while s<=e:
            s*=r
        for k in range(q+1-s):
            insert([y-x for x,y in zip(V[k],V[k+s])])
            if len(piv)==e:
                return True
    return False

# The odd subsequence (E|S_q|)^2/q decreases: the ratio from q to
# q+2 is q(q+2)/(q+1)^2. The following even arity has the same mean
# absolute value. Thus 16/25 is an upper bound for q>=101.
assert 25*(101*comb(100,50))**2 <= 16*101*2**200
hard=[]
for q in range(101,M+1):
    d=(16*q+25-1)//25
    if not period_proof(q,d):
        hard.append(q)
print("two-prime shortcut exceptions for 101..1000000:",hard,flush=True)

# Also handle gates with h constant: h=+-1 gives a signed dictator;
# h=0 gives a symmetric Boolean function. Its degree, if nonconstant,
# is at least r-1 for every prime r<=q+1 (prime windows count minus
# layers mod r). Check the required symmetric singleton bound separately.
axis_bad=[]
for q in range(101,M+1):
    r=primes[bisect_right(primes,q+1)-1]
    if 25*(r-1)<16*q:
        axis_bad.append(q)
print("large symmetric-axis exceptions:",axis_bad,flush=True)

small_bad=[]
for q in list(range(2,101))+hard:
    d=direct_cap(q)
    if period_proof(q,d) or rank_excludes(q,d):
        continue
    surviving=[e for e in range(1,d+1)
               if not gram_excludes(q,e) and not period_proof(q,e)
               and not rank_excludes(q,e)]
    if surviving:
        small_bad.append((q,surviving))
print("nonconstant ternary cases left (arity, possible actual degrees):",
      small_bad,flush=True)

axis_small=[]
for q in range(2,101):
    a=sum(comb(q,k)*abs(q-2*k) for k in range(q+1))
    r=primes[bisect_right(primes,q+1)-1]
    if a*a>(r-1)*4**q:
        axis_small.append(q)
print("small symmetric-axis exceptions:",axis_small,flush=True)
```
