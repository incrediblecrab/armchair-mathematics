```python
from itertools import accumulate
from math import comb, factorial, gcd, lcm, prod
from time import monotonic

try:
    from gmpy2 import mpz as Integer
except ImportError:
    Integer = int

def simplex(r, m):
    if r == 0:
        yield ()
    else:
        for i in range(m + 1):
            for tail in simplex(r - 1, m - i):
                yield (i,) + tail

def columns(g):
    return tuple(i + s for i, s in enumerate(accumulate(g)))

def vand(J):
    return prod(y-x for i, y in enumerate(J) for x in J[:i])

def laplace_plans(level, r):
    plans = []
    for k in range(r, 0, -1):
        children = [[J[:i] + J[i+1:] for i in range(k)] for J in level]
        nxt = sorted({C for cs in children for C in cs})
        idx = {C:i for i,C in enumerate(nxt)}
        plans.append([[(idx[C], k-1+J[i] if (k-1-i)%2 == 0 else -(k+J[i]))
                       for i,C in enumerate(cs)] for J,cs in zip(level,children)])
        level = nxt
    return plans[::-1]

def interpolate(vals):
    a = list(vals)
    ns = []
    for i in range(len(vals)):
        q, rem = divmod(a[0], factorial(i))
        assert not rem
        ns.append(q)
        a = [v-u for u,v in zip(a,a[1:])]
    p = [ns[-1]]
    for i in range(len(ns)-2,-1,-1):
        p = [ns[i]-i*p[0]] + [u-i*v for u,v in zip(p,p[1:])] + [p[-1]]
    return p

def direct(r, J, A, B):
    # Independent extraction from (8.1) at x=1, truncated in a and b.
    m = [{(0,0):1}]
    for n in range(1,r+J[-1]):
        p = {(0,0):1}
        for h in range(1,n):
            q = p.copy()
            for (i,j),c in p.items():
                if i < A:
                    q[i+1,j] = q.get((i+1,j),0) + h*c
                if j < B:
                    q[i,j+1] = q.get((i,j+1),0) + (n-h)*c
            p = q
        m.append(p)
    dp = {0:{(0,0):1}}
    for i in range(r):
        nxt = {}
        for mask,f in dp.items():
            for t,jcol in enumerate(J):
                if mask >> t & 1:
                    continue
                q = nxt.setdefault(mask | (1<<t), {})
                sign = (-1)**((mask >> (t+1)).bit_count())
                for (u,v),c in f.items():
                    for (h,j),s in m[i+jcol].items():
                        if u+h <= A and v+j <= B:
                            key = (u+h,v+j)
                            q[key] = q.get(key,0) + sign*c*s
        dp = nxt
    return dp[(1<<r)-1].get((A,B),0)

def search(r, E):
    start = monotonic()
    D = r*(r-1)//2
    H = D+E
    nodes = list(simplex(r,2*E))
    extra = tuple((2*E+2+i)//r for i in range(r))
    assert sum(extra) == 2*E+2 and extra not in nodes
    nodes.append(extra)
    Js = list(map(columns,nodes))
    Smax = D+max(map(sum,Js))
    N = r-1+max(J[-1] for J in Js)
    plans = laplace_plans(Js,r)
    T = H//2+1
    w = (factorial(r)*(Smax*N*(T+1))**H).bit_length()+1
    base = 1<<w
    mask = (Integer(1) << (w*(H+1)))-1
    low = (Integer(1) << (w*D))-1
    samples = []
    for t in range(T+1):
        m = [Integer(1)]
        for n in range(1,N+1):
            z = Integer(1)
            for h in range(1,(n+1)//2):
                c = h*(n-h)+(n-2*h)**2*t
                z = (z+((n*z)<<w)+((c*z)<<(2*w))) & mask
            if n%2 == 0:
                z = (z+(((n//2)*z)<<w)) & mask
            m.append(z)
        signed = m + [-v for v in reversed(m)]
        v = [Integer(1)]
        for plan in plans:
            v = [sum(v[i]*signed[n] for i,n in terms) & mask for terms in plan]
        batch = []
        for z in v:
            assert not (z & low)
            z = int(z >> (w*D))
            layer = []
            for _ in range(E+1):
                c = ((z+base//2) & (base-1))-base//2
                layer.append(c)
                z = (z-c)>>w
            batch.append(layer)
        samples.append(batch)

    # For defect d=D+e, the coefficient divided by V(J) is a polynomial
    # of total degree <=2e in ALL r gap coordinates g. Sample its Newton
    # coefficients on the integer simplex (no restriction on part sizes).
    index = {g:i for i,g in enumerate(nodes)}
    vs = [vand(J) for J in Js]
    den = lcm(*vs)
    proved = inconclusive = mixed_proved = positive_digits = zero_digits = 0
    first_inconclusive = None
    for e in range(E+1):
        d = D+e
        L = 2*e
        gs = list(simplex(r,L))
        values = {}
        for g in gs+[extra]:
            i = index[g]
            gamma = interpolate([samples[t][i][e] for t in range(d//2+1)])
            assert sum(c*T**h for h,c in enumerate(gamma)) == samples[T][i][e]
            half = [sum(gamma[h]*comb(d-2*h,p-h) for h in range(p+1))
                    for p in range(d//2+1)]
            for p,c in enumerate(half):
                if c < 0:
                    assert direct(r,Js[i],d-p,p) == c
                    print("CONFIRMED NEGATIVE", "I",tuple(range(r)), "J",Js[i],
                          "(x,a,b)",(D+sum(Js[i])-d,d-p,p),"coefficient",c,flush=True)
                    return False
            values[g] = [c*(den//vs[i]) for c in half]
        spare = values.pop(extra)
        for axis in range(r):
            for g in gs:
                if g[axis]:
                    continue
                line = [g[:axis]+(h,)+g[axis+1:] for h in range(L-sum(g)+1)]
                for order in range(1,len(line)):
                    for h in range(len(line)-1,order-1,-1):
                        a,b = values[line[h]],values[line[h-1]]
                        values[line[h]] = [x-y for x,y in zip(a,b)]
        weights = [prod(comb(x,i) for x,i in zip(extra,g)) for g in gs]
        for p in range(d//2+1):
            digits = [values[g][p] for g in gs]
            assert sum(w*c for w,c in zip(weights,digits)) == spare[p]
            if min(digits) >= 0:
                proved += 1
                mixed_proved += p >= 3
                positive_digits += sum(c>0 for c in digits)
                zero_digits += digits.count(0)
            else:
                inconclusive += 1
                if first_inconclusive is None:
                    j = next(j for j,c in enumerate(digits) if c<0)
                    first_inconclusive = (d,p,gs[j],digits[j],den)
            if (r,e,p) == (3,1,2):
                cd = gcd(den,*digits)
                print("Example: r=3,d=4,p=2; coefficient/V(J), Newton basis",
                      "denominator",den//cd,
                      "numerators",[(g,c//cd) for g,c in zip(gs,digits)],flush=True)
    print("r",r,"unrestricted_gaps",r,"e=0..",E,"grid_with_spare",len(nodes),
          "all_gap_layers_proved_up_to_symmetry",proved,"both_a,b>=3",mixed_proved,
          "inconclusive",inconclusive,"first_inconclusive",first_inconclusive,
          "positive_Newton_digits",positive_digits,"zero_Newton_digits",zero_digits,
          "seconds",round(monotonic()-start,2),flush=True)
    return True

for r,E in [(3,7),(4,6),(5,5),(6,4),(7,3)]:
    if not search(r,E):
        break
```
