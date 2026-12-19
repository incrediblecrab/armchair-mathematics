```python
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
from collections import Counter

B = 1 << 144
upper = dict(zip(range(76,86), (
    185569004194508423,55951159966642893,16869909472228039,
    5086469087876627,1533628133838913,462406280716058,
    139420739439903,42036934610551,12314859766956,3554993800743)))
Q = 1024
surv = {n:set() for n in upper}
qpow = [Q**d for d in range(86)]
def ceilroot(a):
    return isqrt(a-1)+1

# Bin the smaller squared limb radius. Its upper limit is floor(n/2)-1
# by the edge-count bound applied to the smaller-order limb. For any cut
# witnessing g<U, the larger squared radius differs by <2 sqrt(85) U.
assert 20 * max(upper.values()) * Q < B
for J in range(4*32, 41*32+1):
    sl = F(J,32)
    S = 32*(J+1)+1
    su = F(S,Q)
    rl = F(isqrt(J*Q*Q//32),Q)
    # P_d(sqrt(su))^2 = v[d]/Q^d, exactly.
    v = [1,S]
    a,b = 1,1
    for d in range(2,86):
        a,b = b,(1 if d%2 else S)*b-Q*a
        v.append(b*b*(S if d%2 else 1))
    # For a fixed distance sum, P_d P_e is maximal at |d-e|<=1:
    # P_j^2-P_{j-1}P_{j+1}=1.
    vp = [v[d//2]*v[(d+1)//2] for d in range(86)]
    mmin = J//32-1  # m=h-d-1 >= floor(r^2)-1 by Lemma 4.1

    @lru_cache(None)
    def options(m,z):
        # z=min(d,3). t counts off-path vertices not adjacent to the maximum.
        # With c distance-two vertices, s-deg is the sum of their
        # Perron ratios. A leaf contributes <=1/r<1/2; each nonleaf
        # can be charged two distinct vertices in layers 2 and 3.
        # These layers use at most t+1_{d>=2}+1_{d>=3} vertices.
        ans=[]
        for t in range(m+1):
            deg=m-t+int(z>0)
            if deg>su or 2*(sl-deg)>t+int(z>=2)+int(z>=3):
                continue
            c=t+int(z>=2)
            # H-w has t edges outside its remaining root path (also t
            # edges total if d=0), so Lemma 4.3 bounds its squared norm.
            M=2+F(ceilroot((t*t+4)*Q*Q),Q)
            if z<3:
                M=min(M,t+max(0,z-1))
            amp=F(0)
            if sl>M:
                if (sl-deg)*(sl-M)>c:
                    continue
                amp=1/(2+2*c/(sl-M)**2)  # Lemma 4.4, squared hub mass
            ans.append((t,amp))
        return ans

    for n,u in upper.items():
        if J//32>n//2-1:
            continue
        joint=(rl*(rl-1)/(n-2*rl-2))**2  # Lemma 6.3 + AM-GM
        flooramp=rl*(rl-1)/(2*(n-rl-1))
        for D in range(n-2-2*mmin,-1,-1):
            # Necessary: product of the two squared hub masses is
            # < U^2 P_{d1}(r1)^2 P_{d2}(r2)^2, including equal radii.
            threshold=F(u*u*vp[D],B*B*qpow[D])
            if joint>=threshold:
                break
            msum=n-2-D
            for m1 in range(mmin,msum//2+1):
                m2=msum-m1
                for z1 in range(4):
                    for z2 in range(4):
                        dlo=z1 if z2==3 else D-z2
                        dhi=D-z2 if z1==3 else z1
                        dlo=max(z1,dlo)
                        dhi=min(D-z2,dhi)
                        if dlo>dhi:
                            continue
                        for t1,a1 in options(m1,z1):
                            for t2,a2 in options(m2,z2):
                                amp=max(flooramp,a1)*max(flooramp,a2)
                                if amp>=threshold:
                                    continue
                                for d1 in range(dlo,dhi+1):
                                    d2=D-d1
                                    assert min(d1,3)==z1 and min(d2,3)==z2
                                    if amp.numerator*B*B*qpow[D] >= amp.denominator*u*u*v[d1]*v[d2]:
                                        continue
                                    limbs=tuple(sorted(((m1,t1,d1),(m2,t2,d2))))
                                    surv[n].add(limbs)

for n,joins in surv.items():
    positive=sorted((a,b) for a,b in joins if a[1]+b[1])
    comets=sorted({(a[0],b[0]) for a,b in joins if not a[1]+b[1]})
    unequal=[(p,q) for q,p in comets if p!=q]
    unresolved=[]
    for p,q in unequal:
        # Lower bound sqrt(p+1)-q/sqrt(q-1), rounded outward.
        if q>=3:
            lb=isqrt((p+1)*B*B)-ceilroot((q*q*B*B+q-2)//(q-1))
            if lb>=upper[n]:
                continue
        unresolved.append((p,q))
    print(n, "cuts",len(joins),"positive",len(positive),
          "defect profiles",dict(Counter(tuple(sorted((a[1],b[1]))) for a,b in positive)),
          "equal k",[a for a,b in comets if a==b],"unequal heads",len(unequal),
          "unresolved unequal",unresolved,"positive sample",positive[:3],flush=True)
```
