```python
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, ceil, floor

# Try to certify whole infinite classes of the same fan-and-leaf search.
# H is a rim cycle plus a connected simple chord graph on its h terminals.
# Write D=max(deg_H), k=n-2*rad(H), t=#subdivided terminal-to-terminal
# rim segments, a=#degree-1 vertices of the chord graph, m=#chords.
#
# A spanning tree extending a D-star gives k>=D-2. Start alternatively
# with a spanning tree of the chords, which has at least a leaves. Attach
# the interior of each subdivided rim segment as a pendant path at one
# end. This never decreases the leaf count and gives t distinct leaves,
# so a,t<=k+2.
#
# By the induced-path theorem quoted in the paper (Corollary 9 proof),
# an induced path P has at least 2r-1 vertices. Take |P|>=2. For its
# complement O, counting path edges exactly gives
# m = sum_{v in O}(d_v-1) - 1 - |E(O)| <= (D-1)(k+1)-1.
#
# First regard every rim arc between terminals as direct (keep parallel
# edges with chords). Terminal degrees i are unchanged. Subdivision adds
# 2*(1/sqrt(2)-1/sqrt(i))*(1/sqrt(2)-1/sqrt(j)) to the squared-
# difference sum F_H=n-2R. Further subdivision adds zero. Thus
# subdivision costs <= B*t. Price each direct edge ij by
# A*(1_{i=3}+1_{j=3})/3 + M*(1-1/i-1/j).
# The two factors sum over all direct edges to a and m, respectively.
# The resulting F_H <= (A+B)(k+2)+M*((D-1)(k+1)-1) can be used
# regardless of which center covers exist. A leaf layer raises radius by
# at most one; a nonempty layer costs at least W=(1-1/(2sqrt(2)))/sqrt(D+1)
# by the singleton formula and nonnegative adjacent-support corrections.

Q=10**10

@lru_cache(None)
def inv(i):
    n=isqrt(Q*Q//i)
    return F(n,Q), F(n+(i*n*n!=Q*Q),Q)

@lru_cache(None)
def diff2(i,j):
    assert i<=j
    if i==j: return F(0)
    return (inv(i)[1]-inv(j)[0])**2

def up(x):
    return F(ceil(Q*x),Q)

def weights(D):
    B=up(2*diff2(2,D))
    W=(1-inv(2)[1]/2)*inv(D+1)[0]
    W=F(floor(Q*W),Q)
    M=max(diff2(i,j)/(1-F(1,i)-F(1,j))
          for i in range(4,D+1) for j in range(i,D+1))
    M=up(M)
    A=max([F(0)]+[3*(diff2(3,j)-M*(1-F(1,3)-F(1,j)))
                   for j in range(4,D+1)])
    A=up(A)
    for i in range(3,D+1):
        for j in range(i,D+1):
            assert diff2(i,j) <= A*(int(i==3)+int(j==3))/3+M*(1-F(1,i)-F(1,j))
    return A,B,M,W

for D in range(4,17):
    A,B,M,W=weights(D)
    slope=1-(A+B)-(D-1)*M
    k0=D-2
    def twice_gap(k):
        return k-2+2*W-(A+B)*(k+2)-M*((D-1)*(k+1)-1)
    if slope<=0:
        print("D",D,"no increasing certificate")
        continue
    K=k0+max(0,ceil(-twice_gap(k0)/slope))
    assert twice_gap(K)>=0
    if K==k0:
        print("D",D,"all orders and lengths, augmented gap >=",
              F(floor(twice_gap(K)*10**6/2),10**6),
              "prices in 1e-10 units",tuple(int(Q*v) for v in (A,B,M,W)))
    else:
        # Independently certify the small-h range for all k. There are
        # at most h*(D-2)/2 chords, with a<=h. Both caps improve the
        # same price certificate. For k>=K the unbounded-h test applies.
        def all_h_up_to(h):
            for k in range(k0,K):
                f=A*min(h,k+2)+B*(k+2)+M*min((D-1)*(k+1)-1,h*(D-2)//2)
                if k-2+2*W<f: return False
            return True
        h=0
        while h<2000 and all_h_up_to(h+1): h+=1
        print("D",D,"certified if k >=",K,"or h <=",h,
              "; remaining k range",(k0,K-1))
```
