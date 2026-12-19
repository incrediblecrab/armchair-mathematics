```python
from fractions import Fraction
from math import factorial, isqrt
from sympy import symbols, expand, Poly

# Certify the k=2 switch symbolically throughout its feasible region.
# a is the source bottom row; target rows before the adjacent switch
# are (p,q,a+1) with first row p-1 instead of p, i.e. (p-1,q,a+1).
u,v,w = symbols("u v w")
a = 1+u
q = a+1+v
p = q+1+w
d = p+q+a
num = (d-2*a-1)*(d-a+1)*(p-q+1)*(p-a+2)*(q-a+1)
den = (d-2*a+1)*(p+2)*(p-q)*(p-a)*(q-a)
gap = Poly(expand(num-den), u,v,w)
assert min(gap.coeffs()) > 0 and gap.coeff_monomial(1)>0
print("k=2: adjacent hook-ratio numerator minus denominator:",
      len(gap.terms()),"positive monomials; constant",gap.coeff_monomial(1))

# A uniform Hall certificate for large first rows at EVERY deficit.
# At d=k+b use the stronger edges (k,tau) -> (k+1,sigma), sigma covered by tau.
# Base coupling on deficits has joint mass f(tau)*f(sigma)/b! per cover.
# Its squared second singular value is (b-2)/b (Young lattice DU-UD=I).
# For A on the b side and C=N(A), Cov(1_A,1_C)=P(A)*(1-P(C)).
# Thus odds(C)/odds(A) >= b/(b-2). Tilting either marginal changes
# its odds by at most max(tilt)/min(tilt). Test the exact comparison.
def children(t):
    for i in range(len(t)):
        if not i or t[i-1]>t[i]:
            yield t[:i]+(t[i]+1,)+t[i+1:]
    yield t+(1,)

def parents(t):
    for i,x in enumerate(t):
        if i+1==len(t) or x>t[i+1]:
            yield t[:i]+((x-1,) if x>1 else ())+t[i+1:]

def dimension(t):
    z=1
    for i,r in enumerate(t):
        for j in range(1,r+1):
            z*=r-j+1+sum(s>=j for s in t[i+1:])
    return factorial(sum(t))//z

F=[{():1}]
for b in range(1,17):
    f={}
    for t,x in F[-1].items():
        for s in children(t):
            f[s]=f.get(s,0)+x
    F.append(f)

def osc(b,k):
    # Unsquared tilt extrema are at (1^b) and (b).
    return Fraction(k*(k+1), k*(k+1)-b*(b-1))**2

def accepts(b,k):
    return osc(b,k)*osc(b-1,k+1)*(b-2)<=b

def cutoff(b):
    lo,hi=b-1,max(b,isqrt(2*b*b*(b-1))+1)
    assert accepts(b,hi)
    while hi-lo>1:
        m=(lo+hi)//2
        if accepts(b,m): hi=m
        else: lo=m
    return hi

for b in range(2,17):
    for k in {b,cutoff(b),2*b+1}:
        vals={t:Fraction(dimension((k,)+t),f)**2 for t,f in F[b].items()}
        assert max(vals.values())==vals[(1,)*b]
        assert min(vals.values())==vals[(b,)]
        assert max(vals.values())/min(vals.values())==osc(b,k)
    # Verify the exact Young-lattice operator used in the gap argument.
    for t in F[b-1]:
        left={}
        for s in children(t):
            for r in parents(s): left[r]=left.get(r,0)+1
        for s in parents(t):
            for r in children(s): left[r]-=1
        assert {r:c for r,c in left.items() if c}=={t:1}

print("exact high-width Hall cutoffs (deficit, first certified width):",
      [(b,cutoff(b)) for b in (3,4,8,16,24,32,64,128,256,520,1000)])

# Exhaustively verify the odds-expansion step on small unperturbed layers,
# using only integer tableau counts and cover neighborhoods.
for b in range(3,8):
    S=list(F[b]); T=list(F[b-1]); ix={t:i for i,t in enumerate(T)}
    neighbors=[sum(1<<ix[t] for t in parents(s)) for s in S]
    J=factorial(b-1); H=factorial(b)
    mass=[0]*(1<<len(T))
    for m in range(1,len(mass)):
        h=m&-m
        mass[m]=mass[m-h]+F[b-1][T[h.bit_length()-1]]**2
    best=None
    def visit(i,n,x):
        global best
        if n==(1<<len(T))-1: return
        if i==len(S):
            if x:
                y=mass[n]
                ratio=Fraction(y*(H-x),x*(J-y))
                if best is None or ratio<best: best=ratio
            return
        visit(i+1,n,x)
        visit(i+1,n|neighbors[i],x+F[b][S[i]]**2)
    visit(0,0,0)
    assert best>=Fraction(b,b-2)
    print("base Hall minimum nontrivial finite odds gain at b =",b,":",best)
```
