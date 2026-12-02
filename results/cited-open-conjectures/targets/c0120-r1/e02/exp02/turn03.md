```python
from fractions import Fraction
from math import comb, prod
from struct import Struct

# Pack a fan exponent table into one Python integer. Each base-2^32 digit
# is one coefficient; even the total coefficient mass fits in one digit.
arcs = ((1,7), (1,6), (2,6), (2,5), (2,4))
B = 13
word = 32
mask = (1 << word) - 1
assert 6**8 * 5 * 4 * 3 * 2 < mask

# For edge-choice counts k1,...,k6, the four indices are
# A=k1+k2, C=k3+k4, D=k4+k5, S=n-k2-k3. The actual z exponent is S-n.
def offset(j):
    A, C, D, S = int(j<=2), int(j in (3,4)), int(j in (4,5)), int(j not in (2,3))
    return word * (((A*B+C)*B+D)*B+S)

shifts = [tuple(offset(j) for j in range(a,b)) for a,b in arcs]
def mul(p, i):
    return sum(p << t for t in shifts[i])

base = 1
for i in range(5):
    base = mul(base, i)

row = Struct("<13I")
binoms = [tuple(comb(h,j) for j in range(h+1)) for h in range(B)]

def products(p, m, remaining, first=0):
    if not remaining:
        yield p, m
    else:
        for i in range(first,5):
            u = list(m)
            u[i] += 1
            yield from products(mul(p,i), tuple(u), remaining-1, i)

best_all = None
totals = [0]*7
bad_example = None
print("degree products h_positive_slices positive_neighbor_triples equalities "
      "negative_dets gaps nonunimodal max_quotient_width min_R", flush=True)

for n in range(5,13):
    counts = [0]*7
    width = 0
    best = None
    for p,m in products(base,(1,1,1,1,1),n-5):
        counts[0] += 1
        mass = prod((b-a)**r for (a,b),r in zip(arcs,m))
        assert mass < mask and p % mask == mass
        data = p.to_bytes(4*B**4, "little")
        eta = sum(m[2:])
        for A in range(eta+1,n+1):
            h = A-eta
            # The other n-A choices are in columns 3,...,6, so both
            # C and D are at most n-A. E=k5+k6 is forced to n-A-C.
            for C in range(n-A+1):
                for D in range(n-A+1):
                    raw = row.unpack_from(data, 4*B*((A*B+C)*B+D))
                    if not any(raw):
                        continue
                    i = next(i for i,v in enumerate(raw) if v)
                    j = next(j for j in range(B-1,-1,-1) if raw[j])
                    lo = i-n
                    H = raw[i:j+1]
                    Q = list(H)
                    for _ in range(h):
                        assert len(Q) >= 2
                        div = [Q[0]]
                        for x in Q[1:-1]:
                            div.append(x-div[-1])
                        assert Q[-1] == div[-1], ("remainder",m,A,C,D,H)
                        Q = div
                    back = [0]*len(H)
                    for k,v in enumerate(Q):
                        for t,b in enumerate(binoms[h]):
                            back[k+t] += v*b
                    assert tuple(back) == H and min(Q) >= 0 and Q[0] and Q[-1]

                    key = (h, m[4]-C, m[3]-D, m[1]+m[2]-(n-A-C))
                    counts[1] += 1
                    width = max(width,len(Q))
                    gap = 0 in Q
                    mode = Q.index(max(Q))
                    nonuni = (any(a>b for a,b in zip(Q[:mode],Q[1:mode+1])) or
                              any(a<b for a,b in zip(Q[mode:],Q[mode+1:])))
                    counts[5] += gap
                    counts[6] += nonuni
                    if (gap or nonuni) and bad_example is None:
                        bad_example = (m,key,lo,H,Q,"gap or nonunimodal")
                    for k in range(1,len(Q)-1):
                        x,y = Q[k]**2,Q[k-1]*Q[k+1]
                        counts[4] += x<y
                        if x<y and bad_example is None:
                            bad_example = (m,key,lo,H,Q,lo+k,x-y)
                        if y:
                            counts[2] += 1
                            counts[3] += x==y
                            if best is None or x*best[1]<best[0]*y:
                                best = (x,y,(m,key,lo,H,tuple(Q),lo+k))
    assert counts[0] == comb(n-1,4)
    totals = [a+b for a,b in zip(totals,counts)]
    print(n,*counts,width,Fraction(*best[:2]) if best else "-",flush=True)
    if best and (best_all is None or best[0]*best_all[1]<best_all[0]*best[1]):
        best_all = best

assert totals[0] == 792
print("totals",*totals)
print("failure:",bad_example)
if best_all:
    print("minimum R:",Fraction(*best_all[:2]))
    print("powers (17,16,26,25,24), key (13,04,05,06), lowest q, H, Q, center q:")
    print(best_all[2])
```
