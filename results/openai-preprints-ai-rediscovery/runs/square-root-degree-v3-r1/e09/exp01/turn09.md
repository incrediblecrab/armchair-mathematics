```python
import itertools
from collections import Counter
import sympy as sp

# Complete the exceptional two-axis selector calculation for unpunctured
# switched flats. Write u>=v for the weights of the pair defining the
# selector, and h=2uv. If both flats see the pair, their selector polarities
# are opposite. We need sqrt(D+h)+L_minus <= 2 sqrt(D).
#
# For the minus side with exactly four axes of weights u,v,a,b,
# the conditional absolute first moment is EXACTLY
# max(u-v,a,b,(u-v+a+b)/2).
# Its forced odd subsets give D >= C = u^2+v^2+a^2+b^2-min(u,v,a,b)^2.
# The first three entries of this max have squares <= C-h. For the last
# entry, it suffices to prove (u-v+a+b)*sqrt(C) <= 2C-h:
#   sqrt(D+h) <= sqrt(D) + h/(2 sqrt(D))
# and sqrt(D)-h/(2 sqrt(D)) increases with D.
#
# Verify this homogeneous quartic throughout each ordered nonnegative cone
# by exact coefficients, NOT by sampling weight vectors. If a cone's
# coefficients do not immediately certify it, subdivide its positive
# orthant along x_i=x_j (in current cone-ray coordinates).

names = ("u","v","a","b")
x = sp.symbols("x0:4")
def ordered_form(order):
    weights = {}
    z = 0
    for name,gap in zip(order,x):
        z += gap
        weights[name] = z
    u,v,a,b = (weights[n] for n in names)
    C = u*u+v*v+a*a+b*b-x[0]**2
    h = 2*u*v
    return sp.Poly((2*C-h)**2-C*(u-v+a+b)**2,*x,domain=sp.ZZ)

def split(f,i,j):
    # x_i >= x_j; substitute x_i <- x_i+x_j, with the old x_j retained.
    return sp.Poly.from_dict(_move(f.as_dict(),i,j),x,domain=sp.ZZ)
def _move(d,i,j):
    from math import comb
    out=Counter()
    for alpha,c in d.items():
        for k in range(alpha[i]+1):
            t=list(alpha)
            t[i]-=k
            t[j]+=k
            out[tuple(t)] += c*comb(alpha[i],k)
    return {t:c for t,c in out.items() if c}

def certify(f,depth=0):
    neg = [t for t,c in f.terms() if c<0]
    if not neg:
        return (1,depth)
    if depth==12:
        return (0,depth)
    pairs=[]
    for i,j in itertools.combinations(range(4),2):
        g,k=split(f,i,j),split(f,j,i)
        bad=[[-int(c) for c in p.coeffs() if c<0] for p in (g,k)]
        pairs.append(((max(map(len,bad)),sum(map(len,bad)),
                       sum(sum(t) for t in bad)),g,k))
    _,g,k=min(pairs,key=lambda t:t[0])
    l,dl=certify(g,depth+1)
    if not l: return 0,dl
    r,dr=certify(k,depth+1)
    return (l+r if r else 0,max(dl,dr))

allok=True
for order in itertools.permutations(names):
    if order.index("u") < order.index("v") or order.index("b") < order.index("a"):
        continue
    f=ordered_form(order)
    n,d=certify(f)
    allok &= bool(n)
    print("order", "<=".join(order),"certified cones",n,"depth",d,flush=True)
print("four-axis destructive estimate certified:",allok)

# Independent cross-check of the two branches' conditional formulas and of
# the combinatorial case split, using exhaustive selector parities with
# at most ten axes. This does not substitute for the quartic certificates.
def meanabs3(c,a,b):
    return sum(abs(c+i*a+j*b) for i in (-1,1) for j in (-1,1))
for c,a,b in itertools.product(range(13),repeat=3):
    assert meanabs3(c,a,b)==max(4*c,4*a,4*b,2*(c+a+b))

# A complete-flat pair has the following geometric constraints:
#  * if the selector relation P is contained in either side's axes, every
#    forced mask w from the OTHER side also forces w xor P.
#  * in particular if |P|=2, the other side contains BOTH or NEITHER:
#    on the actual spectral flat, the two axis points differ by the selector.
#  * for |P|=4,6 with one side consisting precisely of P, any exclusive
#    axis i on the other side forces P union {i}, paying the entire second
#    moment on the potentially exceptional side.
def subsets(t):
    s=t
    while s:
        yield s
        s=(s-1)&t
    yield 0
count=Counter()
for n in range(2,11):
    full=(1<<n)-1
    for p in (2,4,6):
        if p>n: continue
        P=(1<<p)-1
        # A=P for the exceptional full-parity case p=4,6. For p=2
        # enumerate all other axes by their region counts up to permutation.
        for na in range(n-p+1):
            for nb in range(n-p-na+1):
                both=n-p-na-nb
                A=P|(((1<<(na+both))-1)<<p)
                if p>2 and A!=P: continue
                for j in range(p+1):
                    if j==p-1: continue
                    B=((1<<j)-1)|(((1<<(nb+both))-1)<<(p+na))
                    if not B: continue
                    oddA={w for w in subsets(A) if w.bit_count()%2}
                    oddB={w for w in subsets(B) if w.bit_count()%2}
                    forced=oddA|oddB|{w^P for w in oddB}
                    if p>2 and B&~P:
                        assert any((w&P)==P for w in forced)
                        count['full-relation moment paid']+=1
                    if p==2 and j==0:
                        assert all((w|P) in forced for w in oddB)
                        count['disjoint pair cost added to every opposite odd mask']+=1
                    if p==2 and j==2:
                        count['shared pair, opposite polarities']+=1
print("geometry checks",dict(count))
```
