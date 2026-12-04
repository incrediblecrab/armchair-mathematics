```python
from itertools import product
from collections import Counter

# Promote the nine-heavy residual without enumerating the three light labels.
# At modulus Q a packet is 64/Q actual terms. There are four complete heavy
# pairs (0,e1), (ej,e1-ej), j=2,3,4, and one heavy singleton e5.
# Turn 12/13 give this core mod 8, and at least two disjoint 16-term
# light packets of label e1-e5 mod 4. A 16-packet is Q/4 canonical
# copies at modulus Q. This use does NOT require its actual label mod Q.
#
# At each lifting stage exactly one noncanonical column is used oddly.
# Write a_i,b_i for the five forward/reverse counts, v_i=a_i-b_i.
# The resulting correction is (Q/2)*H. The four transverse coordinates
# determine v_1,...,v_4; the first coordinate fixes sum b mod Q.
# Record all targets and independently recompute each returned certificate.

def witness(q, odd, H, cap, light_b):
    d = q//2
    mismatch = [(H>>1).bit_count()%2]+[(H>>j)&1 for j in range(1,5)]
    out = {}
    for v in product(*[(-d,d) if s else (0,) for s in mismatch]):
        # Endpoint and parity constraints for the four complete heavy pairs.
        options = []
        for i in range(4):
            lo = max(0,-v[i])
            hi = min(cap[2*i+1], cap[2*i]-v[i])
            step = 1 if i==0 else 2
            if i:
                lo += (int(i==odd)-lo)%2
            options.append(range(lo,hi+1,step))
        options.append([b for b in light_b if 0<=b+v[4]<=cap[8]])
        if not all(options):
            continue
        reachable = [1]
        for bs in options:
            nxt = 0
            for b in bs:
                nxt |= reachable[-1]<<b
            reachable.append(nxt)
        for t in (q,5*q):
            if t in out:
                continue
            n = t-sum(v)
            if n<0 or n%2 or n//2%q != d*(H&1):
                continue
            B = n//2
            if not reachable[-1]>>B&1:
                continue
            bvec = []
            for bs,R in zip(reversed(options),reversed(reachable[:-1])):
                b = next(b for b in bs if b<=B and R>>(B-b)&1)
                bvec.append(b)
                B -= b
            bvec.reverse()
            avec = [b+x for b,x in zip(bvec,v)]
            assert sum(avec)+sum(bvec)==t
            s = [sum(bvec)]+[avec[i]-bvec[i] for i in range(1,5)]
            assert all((x+d*((H>>j)&1))%q==0 for j,x in enumerate(s))
            out[t] = (avec,bvec)
    return tuple(sorted(out))

for q in (8,16,32,64):
    step = q//4
    cap = [3*q//4]*9
    # Core: no perturbation on the 6 affine basis columns. The three
    # remaining heavy reverse labels lift independently by (Q/2)*h_i.
    # Choose only the designated reverse count oddly; all coarse light
    # blocks have known sum regardless of their individual high digits.
    if q>8:
        Hcore = Counter(witness(q,i,H,cap,range(0,2*step+1,step))
                        for i in (1,2,3) for H in range(1,32))
        print("Q, three core-column tests using only two coarse light blocks:",
              q,sorted(Hcore.items()),flush=True)
    # Once the core is exact mod Q, promote EVERY light label having >=16
    # actual copies. Reserve 16 of this label (one block). Use an odd number
    # of its packets, optionally adding the other intact 16-term block.
    # Its lift of e1-e5 is e1-e5+(Q/2)*H. No other light odd count is used.
    test_b = sorted({j+extra for j in range(1,step+1,2) for extra in (0,step)})
    Hl = Counter()
    missing = []
    for H in range(1,32):
        res = witness(q,4,H,cap,test_b)
        Hl[res] += 1
        if not res:
            missing.append(H)
    print("Q, single active light-column tests, unresolved corrections:",
          q,sorted(Hl.items()),missing,flush=True)

# If the promotion tests close, ALL light types of size >=16 coincide
# with the missing canonical partner exactly in C64. Keep their formal
# multiplicities, but pool them when selecting from this equal point.
# If the pooled mass >=64 we are done. Otherwise there are 10 canonical
# capacities <=63 and at most two noncanonical types, each of size <=15.
# The sum D of ten deficits is at most 25, so the turn-8 interval
# argument applies; extend its local check from each deficit <=15 to 25.
tested = 0
cost = 0
for A in range(26):
    for B in range(26-A):
        for r in range(64):
            V = [v for v in range(B-63,64-A) if v%64==r]
            assert V
            s = min(V,key=abs)
            assert abs(s)<=32
            if len(V)==1:
                assert -A<=s<=B
            for v in V:
                lo,hi = max(0,-v),min(63-B,63-A-v)
                assert lo<=hi and 2*lo+v==abs(v)
                assert 2*hi+v>=126-abs(v)-2*(A+B)
                cost=max(cost,abs(v)-abs(s)+5*32)
            tested+=1
        assert 2*(A+B)<64
print("pooled antipodal endpoint cases, length interval guaranteed:",
      tested,(cost,630-cost-50),"needed:",(290,319))
assert cost<=290 and 630-cost-50>=319
```
