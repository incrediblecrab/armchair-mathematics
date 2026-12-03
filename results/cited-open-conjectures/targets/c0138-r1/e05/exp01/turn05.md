```python
from math import gcd, isqrt
from fractions import Fraction

units = {
    13: ((1,1), (23,17,12,9)),
    29: ((2,1), (1003,457,432,197)),
    61: ((17,5), (1431426452985051,420374148116525,512196468814780,150419292445865)),
    109: ((118,25), (38059147783,8063116965,11778837624,2495435421)),
}

# Audit the global logarithmic-form bound. With D<=8 and heights <1000,
# C bounds the Baker-Wuestholz constant times the three modified heights.
C = 18*24*3**4*256**5*5*1000**3
B = 10**40
assert C < 10**35 and 8*B*2**128 < 5**128
# For b>=B, log(4*(b+2)) <= log(8*B)+log(b/B) <= 128*b/B.
# But |Lambda| <= 2*2^(-2b), contradicting the lower bound.
assert 128*C < B-1
print("BAKER_CONSTANT_UPPER", C)

seeds, found, scored, repeated = set(), set(), [], []
for k, ((u,v), W) in units.items():
    eb = u+6*v
    wb = sum(a*b for a,b in zip(W,(1,6,4,24)))
    # Normalized representatives have |r_+|,|r_-|<=32*wb, |z|<=eb.
    # Interpolating each quadratic coefficient from h,h' gives this bound.
    coeff = eb+6*(32*wb+eb)
    assert coeff < 2**75 and 8*coeff < 2**80 < 2**149
    exps = [e for j in range(eb.bit_length())
            for i in range(-j-1,(32*wb).bit_length()-j)
            for e in (i+1,9-2*j-i,j+1,j+1)]
    # Floor errors in the 384-bit embedding matrix are <12 before scaling.
    assert 12*2**(150-min(exps)) < 2**384 and max(exps) < 234
    seed = {(k,x**4-k*y**4,x,y) for x in range(1,17) for y in range(1,5)
            if gcd(x,k*y)==1 and 0<abs(x**4-k*y**4)<=512 and
            isqrt(abs(x**4-k*y**4))**2!=abs(x**4-k*y**4)}
    seeds |= seed
    ds = {d for _,d,_,_ in seed}

    # Independent exhaustive check of every remaining exponent b<128.
    # lambda=(p+t*q)*sqrt(p^2+t^2*q^2)/sqrt(|d|) >= t^2*q^2/sqrt(512).
    # Normalization gives lambda < W(real)^128, so q < 8*wb^64.
    Q = 8*wb**64
    hits = set()
    def test(p,q):
        d = p**4-k*q**4
        if d in ds and gcd(p,k*q)==1:
            hits.add((k,d,p,q))
    for q in range(1,64):
        for p in range(1,4*q+6):
            test(p,q)

    # For q>=64, |p/q-t| < 512/q^4 <= 1/(8q^2).
    # Hence p/q is also a convergent of this exact dyadic rational,
    # whose distance to t is less than 1/(16Q^2).
    H = 1 << (2*Q.bit_length()+4)
    T = isqrt(isqrt(k*H**4))
    assert T**4 < k*H**4 < (T+1)**4 and 16*Q**2 < H
    n,m = T,H
    a,p,c,q = 0,1,1,0
    count = 0
    while m:
        u,r = divmod(n,m); n,m = m,r
        a,p,c,q = p,u*p+a,q,u*q+c
        if q > Q:
            break
        if q >= 64:
            count += 1
            test(p,q)
    assert q>Q
    found |= hits
    print("CROSSCHECK", k, "wb", wb, "Q_bits", Q.bit_length(),
          "convergents_q>=64", count, "signed_defects", len(ds),
          "solutions", len(hits), "new", sorted(hits-seed))

    for d in sorted(ds):
        pairs = sorted((p,q) for _,D,p,q in hits if D==d)
        if len(pairs)>1:
            repeated.append((k,d,pairs))
    for _,d,p,q in hits:
        if q<2:
            continue
        M,Z = sorted((p**4,k*q**4)); P = abs(d)*p*k*q
        q0 = pow(p,-1,q); p0 = (p*q0-1)//q
        conv = (p+p0)**4 < k*(q+q0)**4 and k*(2*q-q0)**4 < (2*p-p0)**4
        leg = (2*p*q-1)**4, k*(2*q*q)**4, (2*p*q+1)**4
        scored.append((Fraction(M*M,P**3),Fraction(Z*Z,P**3),k,d,p,q,M,P,conv,leg))
        if M*M>P**3:
            assert leg[0]<leg[1]<leg[2] and isqrt(isqrt(k))**4!=k
            print("WIN",(4,k,p,q,d,M,P),M*M-P**3,leg)
assert seeds==found
print("DISTINCT_EQUATIONS",len({(k,d) for k,d,p,q in found}),
      "PRIMITIVE_POSITIVE",len(found),"Q>=2",len(scored),
      "CONVERGENTS_Q>=2",sum(row[-2] for row in scored))
print("REPEATED",repeated)
print("MAX_SMALL_NUMERATOR",max(scored))
print("MAX_LARGE_NUMERATOR",max(row[1] for row in scored))
```
