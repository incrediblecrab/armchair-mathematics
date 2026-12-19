```python
from fractions import Fraction as F
from math import factorial
from sympy import symbols, Poly, expand

# Improve the large-first-row Hall certificate by comparing tilts only
# across individual edges of the Plancherel cover coupling.
#
# For a source set X and its neighborhood Y, let x=P(X), z=P(Y^c),
# delta=1-x-z, E=delta/(xz). Base spectral expansion gives E>=2/(b-2).
# Tilt the JOINT law by the source weight A, with r=min(A)/max(A).
# The new odds gain minus one is at least
# r*delta*(1/x+1/z)=r*E*(1-delta)>=4*r*E/(4+E):
# indeed xz <= (1-delta)/4. Thus it is >=4*r/(2*b-3).
# Replacing the induced right marginal by its desired tilt B costs
# at most eta=osc_edges(A/B) in odds, not osc(A)*osc(B).

def children(t):
    for i in range(len(t)):
        if not i or t[i-1] > t[i]:
            yield t[:i]+(t[i]+1,)+t[i+1:]
    yield t+(1,)

def parents(t):
    for i,c in enumerate(t):
        if i+1 == len(t) or c > t[i+1]:
            yield t[:i]+((c-1,) if c>1 else ())+t[i+1:]

def tilt(t,k):
    v=F(1)
    for i,c in enumerate(t,1):
        v*=F(k+i-c,k+i)
    return v*v

def re(b,k):
    r=F((k+1-b)*(k+b),k*(k+1))**2
    eta=F(k*(k+3-b),(k+1-b)*(k+2))**2
    return r,eta

def passes(b,k):
    r,eta=re(b,k)
    return (eta-1)*(2*b-3) <= 4*r

def cutoff(b):
    lo,hi=b-1,(7*b+2)//3
    assert passes(b,hi)
    while hi-lo>1:
        m=(lo+hi)//2
        if passes(b,m): hi=m
        else: lo=m
    return hi

# Symbolic certificate on the whole cone 3*k >= 7*b, b>=3.
u,v=symbols("u v")
b=3+u
k=(7*b+v)/3
D=(k+1-b)*(k+2)
# eta-1=4*(b-1)*(D+b-1)/D^2.
gap=Poly(expand(3**8*(
    ((k+1-b)*(k+b)*D)**2
    -(2*b-3)*(k*(k+1))**2*(b-1)*(D+b-1)
)),u,v)
assert all(c.is_Integer and c>0 for c in gap.coeffs())
print("linear cone: positive monomials, constant, pure u^8 coefficient:",
      len(gap.terms()),gap.coeff_monomial(1),gap.coeff_monomial(u**8))
print("refined sufficient first widths:",[(b,cutoff(b)) for b in
      (3,4,8,16,24,32,64,128,256,520,1000,10000)])

rows=[{():1}]
for b in range(1,17):
    f={}
    for s,a in rows[-1].items():
        for t in children(s): f[t]=f.get(t,0)+a
    rows.append(f)

# Across t=s+one cell of content c0, the unsquared tilt ratio is
# (k-c0)/(k+1-c0) * product_{c in s}(1-1/(k+1-c)^2).
# Both factors decrease as contents move right/up. The minimum edge
# is row->row, maximum column->column. Verify the extrema exactly.
checked=0
for b in range(3,17):
    for k in sorted({b,cutoff(b),(7*b+2)//3,3*b+1}):
        A={t:tilt(t,k) for t in rows[b]}
        B={s:tilt(s,k+1) for s in rows[b-1]}
        ratios=[w/B[s] for t,w in A.items() for s in parents(t)]
        r,eta=re(b,k)
        assert min(A.values())/max(A.values())==r
        assert min(ratios)==A[(b,)]/B[(b-1,)]
        assert max(ratios)==A[(1,)*b]/B[(1,)*(b-1)]
        assert max(ratios)/min(ratios)==eta
        checked+=len(ratios)
print("individual cover ratios in extrema checks:",checked)

# Independent exact enumeration of all nontrivial cuts on small layers.
# No spectral or tilt bounds are used in computing these Hall margins.
for b in range(3,8):
    k=cutoff(b)
    S=list(rows[b]); T=list(rows[b-1]); ix={t:i for i,t in enumerate(T)}
    def dim(t,k):
        v=F(factorial(k+sum(t)),factorial(k)*factorial(sum(t)))*rows[sum(t)][t]
        for i,c in enumerate(t,1): v*=F(k+i-c,k+i)
        assert v.denominator==1
        return v.numerator
    aa=[dim(t,k)**2 for t in S]
    bb=[dim(t,k+1)**2 for t in T]
    H,J=sum(aa),sum(bb)
    full=(1<<len(T))-1
    mass=[0]*(full+1)
    for m in range(1,full+1):
        bit=m&-m
        mass[m]=mass[m-bit]+bb[bit.bit_length()-1]
    nb=[sum(1<<ix[s] for s in parents(t)) for t in S]
    best=None
    def visit(i,m,a):
        global best
        if m==full: return
        if i==len(S):
            if a:
                y=mass[m]
                gain=F(y*(H-a),a*(J-y))
                if best is None or gain<best: best=gain
            return
        visit(i+1,m,a)
        visit(i+1,m|nb[i],a+aa[i])
    visit(0,0,0)
    r,eta=re(b,k)
    bound=(1+4*r/(2*b-3))/eta
    assert best>=bound>=1
    print("b,k, minimum finite nontrivial tilted odds gain, certified bound:",
          b,k,best,bound)
```
