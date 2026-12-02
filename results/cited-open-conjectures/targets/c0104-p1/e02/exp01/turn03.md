```python
from math import comb, factorial, gcd, lcm, prod
from time import monotonic

try:
    from gmpy2 import mpz as Integer
except ImportError:
    Integer = int

def columns(r, A, B, u, v):
    q = 1 + u
    L = q + 1 + v
    parts = [0]*(r-A-B) + [q]*B + [L]*A
    return tuple(i+h for i,h in enumerate(parts))

def vand(J):
    return prod(y-x for i,y in enumerate(J) for x in J[:i])

def plans_for(targets, r):
    plans = []
    level = targets
    for k in range(r, 0, -1):
        children = [[J[:i]+J[i+1:] for i in range(k)] for J in level]
        nxt = sorted({C for cs in children for C in cs})
        idx = {C:i for i,C in enumerate(nxt)}
        plans.append([[(idx[C], k-1+J[i] if (k-1-i)%2 == 0 else -(k+J[i]))
                       for i,C in enumerate(cs)] for J,cs in zip(level,children)])
        level = nxt
    return plans[::-1]

def interpolate(values):
    a = list(values)
    newton = []
    for j in range(len(values)):
        c, rem = divmod(a[0], factorial(j))
        assert not rem
        newton.append(c)
        a = [v-u for u,v in zip(a,a[1:])]
    p = [newton[-1]]
    for j in range(len(newton)-2,-1,-1):
        p = [newton[j]-j*p[0]] + [u-j*v for u,v in zip(p,p[1:])] + [p[-1]]
    return p

def triangle(m):
    return [(u,t-u) for t in range(m+1) for u in range(t+1)]

def differences(f, m):
    out = {}
    for i in range(m+1):
        col = [f[0,v] for v in range(m-i+1)]
        for j in range(m-i+1):
            out[i,j] = col[0]
            col = [y-x for x,y in zip(col,col[1:])]
        f = {(u,v):f[u+1,v]-f[u,v] for u,v in triangle(m-i-1)}
    return out

def run(r, E):
    start = monotonic()
    D = r*(r-1)//2
    H = D+E
    G = 2*E+1
    nodes = triangle(G)
    profiles = [(A,B) for A in range(1,r) for B in range(1,r-A+1)]
    targets = sorted({columns(r,A,B,u,v) for A,B in profiles for u,v in nodes})
    index = {J:i for i,J in enumerate(targets)}
    Smax = D+max(map(sum,targets))
    N = r-1+max(J[-1] for J in targets)
    T = H//2+1
    w = (factorial(r)*(Smax*N*(T+1))**H).bit_length()+1
    base = 1 << w
    digitmask = base-1
    modulus_mask = (Integer(1) << (w*(H+1)))-1
    lowmask = (Integer(1) << (w*D))-1
    plans = plans_for(targets,r)

    # z records shape degree: x^{-n} P_n = product(1+z*(h*a+(n-h)*b)).
    # At a+b=1, ab=t, paired factors are 1+n*z+c*z^2.
    # Up through z^H the signed digits are bounded by r!*(Smax*N*(T+1))^H.
    samples = []
    for t in range(T+1):
        moments = [Integer(1)]
        for n in range(1,N+1):
            z = Integer(1)
            for h in range(1,(n+1)//2):
                c = h*(n-h)+(n-2*h)**2*t
                z = (z+((n*z)<<w)+((c*z)<<(2*w))) & modulus_mask
            if n%2 == 0:
                z = (z+(((n//2)*z)<<w)) & modulus_mask
            moments.append(z)
        signed = moments + [-z for z in reversed(moments)]
        vals = [Integer(1)]
        for plan in plans:
            vals = [sum(vals[i]*signed[n] for i,n in terms) & modulus_mask
                    for terms in plan]
        batch = []
        for z in vals:
            assert not (z & lowmask)
            z = int(z >> (w*D))
            layer = []
            for e in range(E+1):
                c = ((z+base//2) & digitmask)-base//2
                layer.append(c)
                z = (z-c)>>w
            batch.append(layer)
        samples.append(batch)

    layers = []
    for i,J in enumerate(targets):
        row = []
        for e in range(E+1):
            d = D+e
            gamma = interpolate([samples[t][i][e] for t in range(d//2+1)])
            assert sum(c*T**h for h,c in enumerate(gamma)) == samples[T][i][e]
            half = [sum(gamma[h]*comb(d-2*h,p-h) for h in range(p+1))
                    for p in range(d//2+1)]
            if min(half) < 0:
                p = next(p for p,c in enumerate(half) if c < 0)
                print("CANDIDATE",tuple(range(r)),J,(D+sum(J)-d,d-p,p),half[p],flush=True)
                return False
            if e == 0:
                assert half == [vand(J)*comb(D,p) for p in range(D//2+1)]
            row.append(half)
        layers.append(row)

    # At fixed defect d, each coefficient is alternating in the row variables
    # and in the column variables, of total degree <= 2d (Newton power sums).
    # After dividing out both Vandermondes, degree <= 2d-2D = 2e.
    # Hence a triangular Newton table certifies the entire unbounded quadrant.
    proved = mixed = strict = inconclusive = positive_digits = zero_digits = 0
    first_inconclusive = None
    for A,B in profiles:
        grid = {uv:columns(r,A,B,*uv) for uv in nodes}
        den = lcm(*(vand(J) for J in grid.values()))
        factors = {uv:den//vand(J) for uv,J in grid.items()}
        for e in range(E+1):
            d = D+e
            for p in range(d//2+1):
                f = {uv:factors[uv]*layers[index[J]][e][p] for uv,J in grid.items()}
                tab = differences(f,G)
                assert all(not c for (i,j),c in tab.items() if i+j>2*e)
                digits = [tab[i,j] for i,j in triangle(2*e)]
                if min(digits) >= 0:
                    proved += 1
                    mixed += p >= 3
                    strict += tab[0,0] > 0
                    positive_digits += sum(c>0 for c in digits)
                    zero_digits += digits.count(0)
                else:
                    inconclusive += 1
                    if first_inconclusive is None:
                        first_inconclusive = (A,B,e,p,next((ij,c) for ij,c in tab.items() if c<0))
                if (r,A,B,e,p) == (4,2,1,2,4):
                    g = gcd(den,*digits)
                    print("EXAMPLE r=4 lambda=(L,L,q), d=8, p=4:",
                          "denominator",den//g,
                          "Newton numerators by total degree, u-index ascending",
                          [[tab[i,h-i]//g for i in range(h+1)] for h in range(5)],flush=True)
    print("r",r,"excess_defect",E,"multiplicity_profiles",len(profiles),
          "grid_minors",len(targets),"all_gap_layers_proved_up_to_a,b_symmetry",proved,
          "of_which_both_shape_exponents>=3",mixed,"strict_everywhere",strict,
          "inconclusive",inconclusive,"first_inconclusive",first_inconclusive,
          "positive_Newton_digits",positive_digits,"zero_Newton_digits",zero_digits,
          "seconds",round(monotonic()-start,2),flush=True)
    return True

for r,E in [(3,6),(4,6),(5,6),(6,5),(7,4)]:
    if not run(r,E):
        break
```
