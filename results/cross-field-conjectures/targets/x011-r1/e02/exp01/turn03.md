```python
# Independent certificate: use rational dual witnesses for the original
# 32-class Gram problem, not interval arithmetic on the grouped RMS bound.
from fractions import Fraction as R
from itertools import product
from math import sqrt, ceil
from collections import Counter
import hashlib

beta = R(15, 8)
cap = beta**2
signs = [(1,) + s for s in product((-1, 1), repeat=5)]
cells = [(k, t) for k in (1, 3, 5) for t in (-1, 1)]
def cell(s):
    k = sum(s[:5])
    return cells.index((abs(k), s[5]*(1 if k > 0 else -1)))

# For positive weights u_s constant on the six cells, Cauchy gives
# F^2 <= E[1/u_s] * (q a^T K a + (1-q) tr(K G)), K=E[u_s ss^T].
# K has diagonal d, first-five off-diagonal e, and last-column off-diagonal g.
def moments(vals):
    weights = [vals[cell(s)] for s in signs]
    d = R(sum(weights), 32)
    e = R(sum(w*s[0]*s[1] for w,s in zip(weights, signs)), 32)
    g = R(sum(w*s[0]*s[5] for w,s in zip(weights, signs)), 32)
    z = sum(R(1,w) for w in weights)/32
    return d,e,g,z

# Recheck the non-box endpoint certificate from the previous computation.
w = [1/(abs(sum(s))-R(5,4)) if sum(s) else R(0) for s in signs]
d = sum(w)/32
e = sum(v*s[0]*s[1] for s,v in zip(signs,w))/32
lam = max(d-e,d+5*e)
cost = R(5,16)*R(6,5) + R(119,80)*lam/2
assert cost == R(9553,10560) < beta/(2+R(1,14))

# Build candidate dual weights at the box center. Floating point here
# is only a witness generator: the verifier below uses Fractions only.
def witness(box, m):
    q,Q,b,B,f,F = box
    q,b,f = float((q+Q)/2),float((b+B)/2),float((f+F)/2)
    mu = b+(1-b)*f
    V = (1-b)**2 * (m+(5*f-m)**2-5*f*f)
    X,Y = max(0.,1-mu*mu-V/5),1-b*b
    best, lengths = -1., None
    for j in range(33):
        u = X*j/32
        L = max(0., q*mu*b-(1-q)*sqrt(max(0.,u*Y)))
        sq = []
        for k,t in cells:
            c = (25-k*k)/20
            val = (q*(k*k*mu*mu+b*b) + (1-q)*(k*k*u+Y)
                   + c*(q*V+(1-q)*5*(X-u)) + 2*k*t*L)
            sq.append(sqrt(max(0.,val)))
        avg = sum(p*x for p,x in zip((10,10,5,5,1,1),sq))
        if avg > best:
            best,lengths = avg,sq
    vals = tuple(max(1,round(256/max(1/256,x))) for x in lengths)
    d,e,g,z = moments(vals)
    if g:
        t = max(-5*e, R(1,256),
                R(ceil(256*abs(float(g))*sqrt(Y/max(1e-8,X))),256))
        D,E = d+4*e+t, d+5*g*g/t
    else:
        D,E = max(d-e,d+4*e),d
    return vals,D,E

# Verify diag(D,D,D,D,D,E)-K >= 0: first-five contrast eigenvalue
# and a 2-by-2 block on the first-five mean and the sixth coordinate.
def verify(box,m,cert):
    q,Q,b,B,f,F = box
    vals,D,E = cert
    assert min(vals)>0 and min(D,E)>=0
    d,e,g,z = moments(vals)
    assert D>=d-e and D>=d+4*e and E>=d
    assert (D-d-4*e)*(E-d)>=5*g*g

    # f=(mu-b)/(1-b). On [m/5,(m+1)/5], the sharp upper bound for
    # V=sum_{i<=5}(a_i-mu)^2 is (1-b)^2*(m+(5f-m)^2-5f^2).
    assert R(m,5)<=f<=F<=R(m+1,5)
    result = R(0)
    for p in (q,Q):
        c0 = (1-p)*(5*D+E)
        cm = 5*(p*(d+4*e)-(1-p)*D)
        cb = p*d-(1-p)*E
        cx = 10*p*g
        cv = max(0,p*(d-e)-(1-p)*D)
        def poly(y,t):
            mu = y+(1-y)*t
            V = (1-y)**2*(m+(5*t-m)**2-5*t*t)
            return z*(c0+cm*mu**2+cb*y*y+cx*y*mu+cv*V)
        def bern(row):
            l,c,r = row
            return l,2*c-(l+r)/2,r
        rows = [bern([poly(y,t) for t in (f,(f+F)/2,F)])
                for y in (b,(b+B)/2,B)]
        result = max(result,max(max(bern(col)) for col in zip(*rows)))
    # The unmaximized dual form is affine in q. Both endpoints used the
    # same witness. In b and f each endpoint majorant is biquadratic,
    # hence bounded by its largest tensor-product Bernstein coefficient.
    return result

stack = [(m,(q,Q,R(0),R(1),R(m,5),R(m+1,5)),0)
         for q,Q in ((R(75,128),R(7,8)),(R(7,8),R(1)))
         for m in range(5)]
counts = Counter()
worst = R(0)
maxdepth = 0
digest = hashlib.sha256()
while stack:
    m,box,depth = stack.pop()
    q,Q,b,B,f,F = box
    maxdepth = max(maxdepth,depth)
    if q>=R(7,8) and b+(1-b)*f>=R(19,20):
        counts["endpoint"] += 1
        continue
    cert = witness(box,m)
    bound = verify(box,m,cert)
    if bound <= cap:
        counts["Gram dual"] += 1
        worst = max(worst,bound)
        digest.update(repr((m,box,cert)).encode("ascii"))
        continue
    assert depth < 40, (box, bound)
    i = 2*max(range(3),key=lambda j:(2*(Q-q),B-b,(1-b)*(F-f))[j])
    mid = (box[i]+box[i+1])/2
    l,r = list(box),list(box)
    l[i+1],r[i] = mid,mid
    stack.extend(((m,tuple(r),depth+1),(m,tuple(l),depth+1)))

print("Exact independent Gram-dual cover:",dict(counts),"max depth",maxdepth)
print("Largest squared-objective dual cap:",worst,"<= target",cap)
print("Dual leaves SHA256:",digest.hexdigest())
print("n=6 and deletion to n=7 score bounds:",
      R(1,2)+beta/12, R(1,2)+(R(7,6)*beta)/14)
```
