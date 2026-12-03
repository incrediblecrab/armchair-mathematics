```python
import sympy as S
from functools import cache
from itertools import product, accumulate

z,Y = S.symbols("z Y")  # Y=z^s; z is the Hall--Littlewood parameter

def dom(a,b):
    return all(i>=j for i,j in zip(accumulate(a),accumulate(b)))

def edge_symbols(s,formal):
    # For the formal run, model s by 20. Every exponent below is either
    # a bounded row difference or s plus a bounded row difference.
    def power(d):
        if formal and d>s//2:
            return Y*z**(d-s)
        return z**d

    alpha=(s+2,s+1,s,0)
    beta=(s+1,s+1,s,1)
    states=[]
    for bits in product(range(2),repeat=3):
        b=(0,)+bits+(0,)
        e=tuple(alpha[i]+b[i]-b[i+1] for i in range(4))
        if min(e)>=0 and all(i>=j for i,j in zip(e,e[1:])):
            states.append(e)

    @cache
    def M(e,w):
        # Entries: W(z), d/du P(z,u) at u=0, W(1/z).
        if not dom(e,w):
            return 0,0,0
        if e==w:
            return 1,0,1
        extra=w[-1]-e[-1]
        assert extra in (0,1)
        vals=[0,0,0]
        for r in (range(len(e)-1) if extra else [-1]):
            f=list(e[:-1]); weight=invweight=1; g=0
            if r>=0:
                f[r]-=1
                if f[r]<e[r+1] or not dom(f,w[:-1]):
                    continue
                gap=e[r]-e[r+1]
                weight=(1-power(gap))/(1-z)
                invweight=z*weight/power(gap)
                # Logarithmic u-derivative of this strip weight at u=0:
                # only factors with leg 0 or 1 can contribute.
                g=power(gap-1)-1
                if r+2<len(e):
                    g+=power(gap)-power(e[r]-e[r+2])
            a,b,c=M(tuple(f),w[:-1])
            vals[0]+=weight*a
            vals[1]+=weight*(b+g*a)
            vals[2]+=invweight*c
        return tuple(S.factor(v) for v in vals)

    deriv={}; rev={}
    for e in sorted(states,reverse=True):
        if e==alpha:
            deriv[e]=0; rev[e]=1
            continue
        lo=-M(alpha,e)[1]
        hi=M(alpha,e)[2]
        for f in rev:
            if dom(f,e):
                a=M(f,e)[0]
                lo-=deriv[f]*a
                hi-=rev[f]*a
        deriv[e]=S.factor(lo)
        rev[e]=S.factor(hi)
    return len(states),deriv[beta],S.factor(z*power(s)*rev[beta])

m,lo,hi=edge_symbols(20,True)
print("generic state count:",m)
print("lower: [u] L_beta =",lo)
print("upper: z^(s+1) [W_beta(z)] W_alpha(1/z) =",hi)
for s in (1,2,3,4,5,8):
    n,a,b=edge_symbols(s,False)
    print("s,states,lower residual,upper residual:",s,n,
          S.factor(a-lo.subs(Y,z**s)),S.factor(b-hi.subs(Y,z**s)))
    if s<=4:
        print("upper multiplier at s =",s,":",S.factor(b))

# Compare generic upper formula to the previous run's H_lambda L_beta
# measurements, reversing about D=(3s+4)k+n(mu). Only offsets r<k,
# where specializing u=z^k cannot affect the reversed expansion.
for s,measured in [(1,32),(2,4085),(3,1853080),(4,2076142888),
                   (5,4685307907263)]:
    r=(3*s*s+3*s+2)//2
    assert r<61
    # At u=0, H_lambda=[s-1]_z!/(1-z)^(2s+2).
    # Get a truncated rational series by exact denominator recurrence.
    expr=S.cancel(hi.subs(Y,z**s)*S.prod(1-z**i for i in range(1,s))
                  /(1-z)**(3*s+1))
    nn,dd=map(lambda h:S.Poly(h,z),S.fraction(expr))
    den=[dd.nth(i) for i in range(dd.degree()+1)]
    series=[]
    for i in range(r+1):
        series.append((nn.nth(i)-sum(den[j]*series[i-j]
                                     for j in range(1,min(i,len(den)-1)+1)))/den[0])
    print("s,r,reversed coefficient at r, independent match:",
          s,r,series[-1],series[-1]==measured)
```
