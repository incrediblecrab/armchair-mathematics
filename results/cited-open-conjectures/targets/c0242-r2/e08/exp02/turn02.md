```python
from decimal import Decimal as D, getcontext
from math import isqrt, perm
from collections import Counter

getcontext().prec = 320
S = 10**260
z = int("209845130490614274836996370734444552183394744986468484841889429142547006634323876075426021859121877864266746104407551250389665911190391551668011434703487472154590721806882712477711615256104461820044489841101115134828960798109966737439186626757280336344416677300")
W = 1 << 1088

def ceildiv(x, y):
    return -(-x // y)

def log_bounds(x, y):
    c, e = x-y, x+y
    assert 0 < c < e and 2*c*c <= e*e
    l, h = W*c//e, ceildiv(W*c, e)
    l2, h2 = W*c*c//(e*e), ceildiv(W*c*c, e*e)
    assert 2*h2 <= W
    L = H = 0
    j = 1
    while h > 4:
        L += l//j
        H += ceildiv(h, j)
        l, h = l*l2//W, ceildiv(h*h2, W)
        j += 2
    return 2*L, 2*(H+2*h)

def L_bounds(p, q):
    P, Q = p*p, q*q
    a, b = log_bounds(2*(P-Q), P)
    c, e = log_bounds(P, Q)
    return (P-Q)*a-Q*e, (P-Q)*b-Q*c

assert L_bounds(z, S)[1] < 0 < L_bounds(z+1, S)[0]
assert 4*S*S < z*z and 2*(z+1)**2 < 9*S*S

lo, ld, hi, hd = z, S, z+1, S
p0, p1, q0, q1 = 0, 1, 1, 0
lowers = []
i = 0
while ld and hd and lo//ld == hi//hd:
    k = lo//ld
    p0, p1, q0, q1 = p1, k*p1+p0, q1, k*q1+q0
    if i % 2 == 0:
        assert p1*S < z*q1
        lowers.append((i, p1, q1))
    lo, ld, hi, hd = hd, hi%hd, ld, lo%ld
    i += 1

# Necessary global bound, not a heuristic scale cutoff:
# T=2m+1, g(s)=log(C0/Cs)=2 sum_{j<=s} atanh((2j-1)/T).
# g(s)/s^2 is a strictly increasing weighted mean, with weights 2j-1.
# At a hit r=v^2/u^2>2, a=log(2(r-1)/r)=g(u), and
# g(v)-r*g(u)=-L(r)>0, hence r<R<9/2 and a<1/2.
# T>2u^2/a. Subtract the linear terms, discard the negative tail,
# and use atanh(x)-x <= x^3/[3(1-x^2)] for each term of g(v).
# Summing odd cubes gives
# a*(R-r) <= -L(r) < r^2*a^3/[6*u^2*(1-r*a^2/u^2)].
# Thus u^2*(R-r)<27/23 using u>=2. For v/u=p/q reduced, u=dq:
# q^2*(sqrt(R)-p/q)<27/[23*d^2*(sqrt(R)+p/q)]<1/2.
# Legendre's criterion forces a lower regular convergent, and
# d^2*(R*q^2-p^2)<27/23 bounds ALL even multipliers for each slope.

def compare(m, s, num, den, target):
    # Sign of den*perm(m,s)-num*perm(m+s,s), or None if unresolved.
    if s <= 5000:
        h = den*perm(m, s)-num*perm(m+s, s)
        return (h > 0)-(h < 0)
    T, b = 2*m+1, 2*s-1
    assert 0 < b < T
    # Rigorous bounds on W*g(s). Keep linear and cubic terms;
    # the remaining tail is <= 2*s^2*b^4/[5*T^3*(T^2-b^2)].
    h = W*2*s*s*(3*T*T+2*s*s-1)
    k = 3*T**3
    L = h//k
    H = ceildiv(h, k) + ceildiv(2*W*s*s*b**4, 5*T**3*(T*T-b*b))
    if L > target[1]:
        return -1
    if H < target[0]:
        return 1
    return None

scale_counts, outcomes = Counter(), Counter()
nonempty, brackets, unresolved, hits = [], [], [], []
for i, p, q in lowers:
    P, Q = p*p, q*q
    E = z*z*Q-S*S*P
    assert E > 0
    dmax = isqrt(27*S*S//(23*E))
    scale_counts[dmax//2] += 1
    if dmax < 2:
        continue
    nonempty.append((i, dmax//2))
    den = 2*(P-Q)
    bounds = log_bounds(den, P)
    a = (D(den)/P).ln()
    for d in range(2, dmax+1, 2):
        u, v = d*q, d*p
        guess = max(v, int(D(u*u)/a+a/6-D("0.5")))
        samples = {}
        for m in (guess, guess+1, guess-1, guess+2, guess-2):
            if m < v:
                continue
            sign = compare(m, u, P, den, bounds)
            samples[m] = sign
            if sign == 0:
                t = compare(m, v, Q, den, log_bounds(den, Q))
                if t is None:
                    unresolved.append((i,p,q,d,m,"outer product"))
                elif t == 0:
                    hits.append((p,q,d,u,v,m))
                else:
                    outcomes["outer product nonzero"] += 1
                break
            if samples.get(m) == 1 and m == v:
                outcomes["root below domain"] += 1
                break
            h = next((h for h in (m-1,m)
                      if samples.get(h) == -1 and samples.get(h+1) == 1), None)
            if h is not None:
                outcomes["strict adjacent signs"] += 1
                brackets.append((i,d,u,v,h))
                break
        else:
            unresolved.append((i,p,q,d,guess,samples))

print("lower convergents", len(lowers), "last index, p, q:", lowers[-1])
print("number of slopes by number of even scales surviving global bound:", sorted(scale_counts.items()))
print("nonempty slopes (index, number of even scales):", nonempty)
print("exact monotone test outcomes:", dict(outcomes), "unresolved:", unresolved, "hits:", hits)
if brackets:
    print("largest bracket (index,d,u,v,m), signs at m,m+1 = -,+:", max(brackets,key=lambda x:x[-1]))
    for idx in (8, 204, 266):
        print("brackets for ranked index", idx, [(d,h) for i,d,u,v,h in brackets if i==idx])
assert sum(k*c for k,c in scale_counts.items()) == sum(outcomes.values())+len(unresolved)+len(hits)
if not unresolved and not hits:
    Qmax = lowers[-1][2]
    print("all even-radius five-jump profiles excluded at every m for reduced denominator q <=", Qmax)
    # At a hit n=T>2*u^2/a>4*u^2; any untested q is >= Qmax+1 and d>=2.
    print("in particular excluded at every odd n <=", 16*(Qmax+1)**2-1)
for p,q,d,u,v,m in hits:
    print("REBUILD: n =", 2*m+1, "start at zero; toggle after", [m-v,m-u,m,m+u,m+v])
    print("centered J moments 0..3 zero; absolute fourth moment = 2*v^2*(v^2-u^2)*comb(2*m,m-v)")
```
