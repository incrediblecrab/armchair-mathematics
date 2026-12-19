```python
from math import gcd, isqrt
from fractions import Fraction
from time import monotonic

# Reverse the same fourth-power search: fix (u,v) and find candidate (a,b).
KMAX = 100_000
QLO, QHI = 300_000_000, 10**80
L = 1 << (QHI.bit_length() + 8)
S = L << 64
AMAX = isqrt(QHI)
SQ64 = {i*i % 64 for i in range(64)}

def root_centers(m, u, v, k, sm):
    # y/S approximates tan(arg(u+v*sqrt(-m))/4). No floating point.
    y2 = sm*v*S // (isqrt(k*S*S) + u*S)
    y = y2*S // (S + isqrt(S*S + y2*y2))
    centers = sorted((
        -y*L // sm,
        (S-y)*S*L // ((S+y)*sm),
        S*S*L // (sm*y),
        -(S+y)*S*L // ((S-y)*sm),
    ))
    def poly(t):
        e, f = L*L - m*t*t, 2*L*t
        return v*(e*e - m*f*f) + 2*u*e*f
    assert all(centers[i]+2 < centers[i+1]-1 for i in range(3))
    for n in centers:
        assert poly(n-1)*poly(n+2) < 0
    return centers

def scan(m):
    start = monotonic()
    sm = isqrt(m*S*S)
    dirs = tested = bounds_above_one = squares = eligible = convs = wins = 0
    best = {}
    def retain(key, num, den, data):
        old = best.get(key)
        if old is None or num*old[1] > old[0]*den:
            best[key] = num, den, data

    for u in range(isqrt(KMAX)+1):
        for v in range(1, isqrt((KMAX-u*u)//m)+1):
            k = u*u + m*v*v
            if isqrt(k)**2 == k or gcd(u,v) != 1:
                continue
            dirs += 1
            seen = set()
            kfactor = m**12*k**7
            for n in root_centers(m,u,v,k,sm):
                # If R>1, h<q^(1/3), and the angle from a+b*sqrt(-m)
                # to the nearest zero of Im((a+b*sqrt(-m))^4*(u+v*sqrt(-m)))
                # is <= pi*sqrt(m)*h/(8*q²*sqrt(k)). Since cos(theta)=a/sqrt(q),
                # the nearest root slope t satisfies a²*|t-b/a| < h/(q*sqrt(k)).
                # Adding <=2*a²/L still gives <1/2: Legendre for rational n/L.
                N, D = n, L
                b0, a0, b, a = 0, 1, 1, 0
                while D:
                    digit, r = divmod(N,D)
                    N,D = D,r
                    b0,b = b,digit*b+b0
                    a0,a = a,digit*a+a0
                    if a > AMAX:
                        break
                    q = a*a + m*b*b
                    if not (QLO < q <= QHI and q & 1) or (a,b) in seen:
                        continue
                    seen.add((a,b))
                    tested += 1
                    e, f = a*a-m*b*b, 2*a*b
                    A, B = e*e-m*f*f, 2*e*f
                    h = abs(A*v+B*u)
                    assert h
                    x = abs(A*u-m*B*v)
                    data = (m,a,b,u,v,q,k,h,x)
                    # Compare exact norm bounds; bit lengths avoid constructing
                    # high powers for most directions that cannot set a record.
                    old = best.get("norm_bound_fourth_power")
                    upperbits = 8*q.bit_length()
                    lowerbits = kfactor.bit_length()-1 + 24*(h.bit_length()-1)
                    if old is None or upperbits + old[1].bit_length() >= lowerbits + old[0].bit_length()-1 or upperbits >= lowerbits:
                        top, bot = q**8, kfactor*h**24
                        bounds_above_one += top > bot
                        retain("norm_bound_fourth_power", top, bot, data)
                    if (x & 63) not in SQ64:
                        continue
                    p = isqrt(x)
                    if p*p != x or p == 0:
                        continue
                    squares += 1
                    if gcd(p,k*q) != 1:
                        continue
                    eligible += 1
                    defect = m*h*h
                    assert k*q**4-p**4 == defect
                    P = defect*p*k*q
                    num, den = p**5, (defect*k*q)**3
                    assert num*P**3 == den*p**8
                    data += (p,P)
                    retain("square_score",num,den,data)
                    t = (-pow(p,-1,q)) % q
                    r = (p*t+1)//q
                    conv = k*(q+t)**4 < (p+r)**4
                    if conv:
                        convs += 1
                        retain("convergent_score",num,den,data)
                    if num > den:
                        assert conv
                        wins += 1
                        print("WIN", data, "M^2-P^3", p**8-P**3, flush=True)
    print("m",m,"k<=",KMAX,"q in",(QLO,QHI),
          "directions,candidate_pairs,U>1,squares,coprime,convergents,wins",
          (dirs,tested,bounds_above_one,squares,eligible,convs,wins),
          "seconds",round(monotonic()-start,1),flush=True)
    for key,(n,d,data) in best.items():
        print(key,Fraction(n,d),"parameters",data,flush=True)

for m in (1,2):
    scan(m)
```
