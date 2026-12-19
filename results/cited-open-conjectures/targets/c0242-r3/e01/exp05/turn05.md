```python
import math
import time
from functools import lru_cache
import numpy as np

# Extend the all-radii dimension sweep, using the certified exclusions
# d4 <= 160 and d4-d0 <= 60 from runs 1 and 4.
start = time.monotonic()
M, P = 131072, 1000000007
N = 2*M + 512
idx = np.arange(N+1, dtype=np.int32)
lpf = np.ones(N+1, dtype=np.int32)
primes = []
for p in range(2,N+1):
    if lpf[p] == 1:
        primes.append(p)
        lpf[p::p] = p
G = int(np.diff(primes).max())
assert primes[-1] > 2*M and G < 255

# For p>m, among B_d the nonmultiples of p are exactly d>=p-m.
# A prime in (m+c,m+f] thus leaves just f, or e and f. In the
# latter case the two moments force p | (f-e)(f+e), impossible:
# e+f is even and 0<e+f<2p. Consequently f <= c+G.
#
# More generally, if p>2f divides one integer in [m-f+1,m+f],
# it divides no other there. By B_d/B_(d-1)=(m-d+1)/(m+d),
# the minimum p-adic valuation is attained at just one or two
# occupied radii if this integer lies in (m-c,m-a] or (m+c,m+f].
# After common division by p^min, the two moments are impossible
# modulo p: any two radii have distinct squares modulo p.
thresholds = sorted({(1<<k)*i for k in range(16) for i in (4,5,6,7)})
maxc = (M+4)//5 + 2*(M+1).bit_length()
thresholds = thresholds[:int(np.searchsorted(thresholds,2*(maxc+G)))+1]
C = np.arange(maxc+1,dtype=np.int32)
level = np.searchsorted(thresholds,2*(C+G))
slack = np.empty((len(thresholds),N),dtype=np.uint8)
for i,t in enumerate(thresholds):
    nxt = np.minimum.accumulate(np.where(lpf>t,idx,N+1)[::-1])[::-1]
    slack[i] = np.minimum(G,nxt[1:]-idx[:-1]-1)

# If a>=u*m/1024, rho=B_(a+1)/B_a <= (1024-u)/(1024+u).
# A positive B_b+B_c-B_a requires rho^(c-a)>1-rho.
gapcap = np.zeros(1025,dtype=np.int32)
gapcap[0] = G
for u in range(1,1025):
    for j in range(1,G+1):
        if (1024-u)**j <= 2*u*(1024+u)**(j-1):
            break
        gapcap[u] = j

# Residues of B_d/(2m)! modulo P; multiplication fits signed int64.
fact = 1
for i in range(2,2*M+1):
    fact = fact*i%P
iv = np.empty(2*M+1,dtype=np.int64)
v = pow(fact,-1,P)
for i in range(2*M,0,-1):
    iv[i] = v
    v = v*i%P
iv[0] = v
assert v == 1

@lru_cache(maxsize=4000)
def inner(g,j0):
    # j=c-a is odd, k=c-b is positive even.
    pairs = [(j,k) for j in range(j0+(1-j0)%2,g+1,2)
                    for k in range(2,j,2)]
    return np.array(pairs,dtype=np.int32).reshape(-1,2).T

@lru_cache(maxsize=4000)
def outer(g,h0):
    # h=f-c and i=e-c are odd.
    pairs = [(h,i) for h in range(h0+(1-h0)%2,g+1,2)
                    for i in range(1,h,2)]
    return np.array(pairs,dtype=np.int32).reshape(-1,2).T

ncenters = nleft = nright = modhits = zero = both = 0
last = 5449
for m in range(5450,M+1):
    if time.monotonic()-start > 235:
        break
    # a<m/5: otherwise rho<=2/3 and rho+rho^3<1.
    # B_c/B_a>1-rho>=1/(m+1); beyond ceil(m/5) each adjacent
    # ratio is <=2/3, so the following upper bound on c is safe.
    cm = (m+4)//5 + 2*(m+1).bit_length()
    assert m-cm > 2*(cm+G)
    # This assertion makes the prime-gap cap G valid on the lower
    # interval too, independently of rounding the LPF thresholds up.
    c = C[4:cm+1]
    lev = level[4:cm+1]
    g1 = np.minimum(slack[lev,m-c],c-1)
    g2 = slack[lev,m+c].astype(np.int32)
    keep = (g1+g2>=62) & (c+g2>=161) & (g1>=3) & (g2>=3)
    c,g1,g2 = c[keep],g1[keep],g2[keep]
    g1 = np.minimum(g1,gapcap[(c-g1)*1024//m])
    keep = (g1+g2>=62) & (g1>=3)
    for cc,g,h in zip(c[keep].tolist(),g1[keep].tolist(),g2[keep].tolist()):
        j,k = inner(g,max(3,62-h))
        z,i = outer(h,max(3,62-g,161-cc))
        if not len(j) or not len(z):
            continue
        ncenters += 1
        nleft += len(j)
        nright += len(z)
        ds = C[:g+h+1] + (cc-g)
        B = iv[m-ds]*iv[m+ds]%P
        left = (B[g-k]+B[g]-B[g-j])%P
        right = (B[g+i]+B[g+z])%P
        for match in np.intersect1d(left,right):
            for l in np.flatnonzero(left==match):
                for o in np.flatnonzero(right==match):
                    radii = tuple(map(int,(cc-j[l],cc-k[l],cc,cc+i[o],cc+z[o])))
                    a,b,_,e,f = radii
                    if f-a<=60:
                        continue
                    modhits += 1
                    # Exact common integer scaling, no factorial of 2m.
                    x,y,H = m-a,m+a+1,f-a
                    V = [s*math.prod(range(x-d+a+1,x+1))*math.prod(range(y+d-a,y+H))
                         for s,d in zip((1,-1,-1,1,1),radii)]
                    if sum(V):
                        continue
                    zero += 1
                    if sum(v*d*d for v,d in zip(V,radii)):
                        continue
                    both += 1
                    div = math.gcd(*V)
                    V = [v//div for v in V]
                    fourth = sum(v*d**4 for v,d in zip(V,radii))
                    assert fourth>0
                    print("COUNTEREXAMPLE n,radii,primitive weights,moments",
                          2*m,radii,V,(0,0,fourth),flush=True)
    last = m
    if m%16384==0:
        print("through m",m,"remaining middle radii",ncenters,
              "modular matches",modhits,"elapsed",round(time.monotonic()-start,1),flush=True)
print("COMPLETE combined all-radii even n range",8194,2*last,
      "new m range",5450,last,"prime gap cap",G,"remaining middle radii",ncenters,
      "inner/outer pair counts",nleft,nright,"modular matches",modhits,
      "exact zeroth equalities among remaining tuples",zero,"both",both,flush=True)
```
