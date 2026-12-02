```python
from functools import cache
from math import prod

# lift=True: r=6, Y=p^(n-6). Return D*G rather than G, where
# D=prod_{j=1}^5 (p^j-1), so every sample is polynomial in p and Y.
def gamma_evaluator(p, k, r, delete, lift=False):
    @cache
    def gauss(d, h):
        if not 0 <= h <= d:
            return 0
        if h == 0 or h == d:
            return 1
        return gauss(d-1, h-1) + p**h * gauss(d-1, h)

    @cache
    def step(d, s, e, t):
        h = e-t
        if not (0 <= t <= s and 0 <= h <= d-s) or (delete and t == 0):
            return 0
        return gauss(d-s, h) * p**(t*(d-s-h)) * (k if (s,t) == (2,1) else 1)

    @cache
    def lower(d, s, mask):
        if not mask:
            return 1
        e = mask.bit_length()
        rest = mask ^ (1 << (e-1))
        return sum(step(d,s,e,t)*lower(e,t,rest) for t in range(min(s,e)+1))

    full = (1 << (r-1))-1
    D = prod(p**j-1 for j in range(1,6)) if lift else 1

    def evaluate(Y=1):
        @cache
        def top(e,t):
            if not lift:
                return step(r,2,e,t)
            h = e-t
            # D times [n-2 choose h]_p, including its zero at n=6,h=5.
            scaled_gauss = (prod(p**(4-i)*Y-1 for i in range(h))
                            * prod(p**j-1 for j in range(h+1,6)))
            return scaled_gauss * p**(t*(4-h)) * Y**t * (k if t == 1 else 1)

        beta = [D]
        for mask in range(1,full+1):
            e = mask.bit_length()
            rest = mask ^ (1 << (e-1))
            beta.append(sum(top(e,t)*lower(e,t,rest) for t in range(min(2,e)+1)))
        for j in range(r-1):
            bit = 1 << j
            for mask in range(full+1):
                if mask & bit:
                    beta[mask] -= beta[mask ^ bit]
        g = [0]*((r-1)//2+1)
        for S in range(1 << (r-2)):
            if not S & (S << 1):
                g[S.bit_count()] += beta[full ^ S]
        return tuple(g)
    return evaluate

# Coefficients in u of disc_z(L(z)+u*R(z)). By homogeneity these
# certify signs for every nonnegative combination of the endpoints.
def mixed_disc(L,R):
    terms = ([(1,(1,1)),(-4,(0,2))] if len(L)==3 else
             [(1,(1,1,2,2)),(-4,(0,2,2,2)),(-4,(1,1,1,3)),
              (-27,(0,0,3,3)),(18,(0,1,2,3))])
    out = [0]*(len(terms[0][1])+1)
    for weight, indices in terms:
        a = [weight]
        for i in indices:
            b = [0]*(len(a)+1)
            for j,v in enumerate(a):
                b[j] += v*L[i]
                b[j+1] += v*R[i]
            a = b
        out = [x+y for x,y in zip(out,a)]
    return out

def newton(values):
    a = list(values)
    out = []
    while a:
        out.append(a[0])
        a = [v-u for u,v in zip(a,a[1:])]
    return out

for r,delete in [(6,False),(6,True),(7,False)]:
    L,R = [gamma_evaluator(2,k,r,delete)() for k in (2,3)]
    if not delete:
        assert R[0] == 2**(r*(r-1)//2)
    print("p=2, n=r =",r,"delete =",delete,"G(2),G(3) =",L,R,
          "mixed discriminants =",mixed_disc(L,R),flush=True)

# Exact Newton-basis sign certificates on all integer p>=2,Y>=1.
# At fixed n=r, each flag has p-degree <= binom(r,2).
# In the lifted case the largest flat has e<=5: clearing D adds 15
# to the p-degree bound 15, and the Y-degree is <=e. Discriminant
# degrees are therefore (60,10), 30, and 84 respectively.
for name,r,delete,lift,pdeg,ydeg in [
    ("rank 6 retained, all n>=6",6,False,True,60,10),
    ("rank 6 deleted, n=6",6,True,False,30,0),
    ("rank 7 retained, n=7",7,False,False,84,0),
]:
    data = []
    for p in range(2,2+pdeg+2):
        L,R = [gamma_evaluator(p,k,r,delete,lift) for k in (2,p+1)]
        row = [mixed_disc(L(y),R(y)) for y in range(1,1+ydeg+2)]
        if lift and p==2:
            D = prod(p**j-1 for j in range(1,6))
            for k,fn in [(2,L),(p+1,R)]:
                assert fn(1) == tuple(D*v for v in gamma_evaluator(p,k,r,False)())
        data.append([newton(column) for column in zip(*row)])
    print(name,flush=True)
    for h in range(len(data[0])):
        assert all(row[h][ydeg+1]==0 for row in data)
        coeff = {}
        for j in range(ydeg+1):
            a = newton(row[h][j] for row in data)
            assert a[pdeg+1] == 0
            coeff.update({(i,j):v for i,v in enumerate(a[:-1])})
        neg = [(ij,v) for ij,v in coeff.items() if v<0]
        print(" u^",h,"positive,zero,negative =",
              (sum(v>0 for v in coeff.values()),sum(v==0 for v in coeff.values()),len(neg)),
              "constant =",coeff[0,0],"first negative =",neg[:1],flush=True)
```
