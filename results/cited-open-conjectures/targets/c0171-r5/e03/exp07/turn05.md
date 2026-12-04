```python
from math import isqrt
from fractions import Fraction
import numpy as np

# Single prefix chain plus complements, arbitrary multiplicities. Choose
# a protected path visiting one representative of each of the 2d sites:
# follow parents from a bottom vertex up one arm, and from the first site
# above bottom on the opposite arm to the unique top. Peel all unprotected
# vertices of degree <=4. Allow wrap edges even if the protected path is
# not closed. If copies survive, each has degree >=5 and total copies q>=3.
#
# For an internal protected site use its two original path neighbors.
# The possible two endpoints cost at most 2(1-1/sqrt(2)) in TOTAL in 2R
# versus charging degree 2 everywhere. Write c for copies here, z for
# copies at other sites within distance 2, so 0<=z<=q-c. As in turn 4,
# transfer phi(c) to each of the <=4 neighboring sites, phi subadditive.
# Search for a certificate: total gain from the copy sites pays BOTH ends.
S = 1 << 22
Q = 1000*S
C, Z = 256, 65536
def rt(n): return isqrt(n*S*S)
root1 = np.array([rt(1+i) for i in range(Z+1)],dtype=np.int64)
ends = list(range(129))
while ends[-1] < Z:
    ends.append(min(Z,ends[-1]+max(1,ends[-1]//128)))
zl = np.array(ends[:-1],dtype=np.int64)
zu = np.array(ends[1:],dtype=np.int64)-1
cs = np.arange(C,dtype=np.int64)[:,None]
def ratio(t):
    return np.array([0]+[isqrt(t*S*S//i) for i in range(1,2+C+Z)],dtype=np.int64)
r2,r5 = ratio(2),ratio(5)
base = 1000*(r2[2+cs+zu]+cs*r5[2+cs+zu])
endpoint = 2*(Q-1000*isqrt(S*S//2))
def cert(p):
    # For c>=C put x=z/c. Outside the positive constant 3p/1000,
    # the bound is sqrt(c) times the expression bounded below here.
    tmin = 10*Q
    for i in range(32*256):
        # x in [i/256,(i+1)/256]; 2/c<=2/256 and 1/c<=1/256.
        a = isqrt(5*256*S*S//(256+2+i+1))
        b = isqrt(i*S*S//256)
        f = 1000*a+p*b-4*p*(isqrt(257*S*S//256)+1)
        tmin=min(tmin,f)
    tmin=min(tmin,p*rt(32)-4*p*(isqrt(257*S*S//256)+1))
    if tmin<0: return
    largec=16*tmin+3*p*S-Q
    # z>=Z,c<C: ignore positive first term; use c<=C.
    largez=p*(root1[Z]-S)-4*p*(root1[C]+1-S)-Q
    # All entries are lower bounds on local gain over 1 in directed sum.
    A=(base+p*(root1[zl]-S)-4*p*(root1[cs]+(cs!=0)-S)-Q)
    unlimited=np.minimum(A.min(axis=1),largez)
    if min(largec,largez,unlimited[0])<0: return
    # Certify gain for every partition of q into positive site sizes.
    # For small q, z<=q-c. Beyond qmax use unrestricted bounds, capped
    # knapsack to include arbitrarily large q and arbitrarily many sites.
    qmax=64
    gain={}
    parts={}
    for q in range(3,qmax+1):
        dp=[(0,())]
        for j in range(1,q+1):
            dp.append(min((dp[j-c][0]+int(A[c,:q-c+1].min()),dp[j-c][1]+(c,))
                          for c in range(1,j+1)))
        gain[q],parts[q]=dp[q]
    # Nonnegative singleton-site bound means extra parts never hurt.
    if min(unlimited[1:])<0: return
    dp=[(0,())]
    for j in range(1,qmax+2):
        dp.append(min([(int(unlimited[c])+dp[max(0,j-c)][0],(c,)+dp[max(0,j-c)][1])
                       for c in range(1,C)]+[(largec,("large",))]))
    gain[qmax+1],parts[qmax+1]=dp[-1]
    q=min(gain,key=gain.get)
    return gain[q]-endpoint,p,q,parts[q],list(map(int,unlimited[:9])),int(largec),gain,parts

best=None
for p in range(443,477):
    ans=cert(p)
    if ans and (best is None or ans[0]>best[0]):best=ans
if best is None:
    print("no nonnegative local bound")
else:
    z,p,q,part,small,tail,gain,parts=best
    print("p/1000",p,"denominator",Q,"endpoint penalty numerator <=",endpoint)
    print("worst net gain numerator",z,"q (65 means >=65)",q,"partition",part)
    print("unrestricted local gains c=0..8",small,"c>=256 lower numerator",tail)
    print("q, total gain numerator, partition",[(q,gain[q],parts[q]) for q in (3,4,5,6,7,8,12,16,32,64,65)])
```

