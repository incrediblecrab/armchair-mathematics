```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb

# General fixed-d certificate: bound the time needed for both signed root
# rows to have the signs of their binomial limits, uniformly in block order.
# Q is the larger of the two target y,z degrees; the smaller is Q-1.
def bound(Q):
    U = 2*Q * 2**Q
    # (1-1/u)^u < 1/2. The choices below enforce respectively
    # 2^Q(1-1/Q)^k < 1/U and
    # [(8Q+1)(16Q+1)]^Q (1-1/(2Q))^m < 1/(U*[Q(Q+1)]^Q).
    k = Q * (2**Q * U).bit_length()
    m = 2*Q * (U*((8*Q+1)*(16*Q+1)*Q*(Q+1))**Q).bit_length()
    return k, m

def angles(d,e):
    Q = 2*d+2*e
    roots = []
    for z,q in enumerate((Q,Q-1)):
        # At t=-tan^2(theta), the binomial section is proportional to
        # cos(q theta) or sin(q theta), according as e=0 or e=1.
        rr = [Fraction(j,2*q) for j in range(1,q) if j%2==1-e]
        assert len(rr)==(q-e)//2
        roots.extend((u,z) for u in rr)
    roots.sort(reverse=True)  # increasing order of t
    assert roots[0][1]==e
    assert all(x>y and z!=w for (x,z),(y,w) in zip(roots,roots[1:]))
    margins = []
    for (x,_),(y,_) in zip(roots,roots[1:]):
        theta = (x+y)/2  # in units of pi; endpoints use indicators instead
        for q in (Q,Q-1):
            arg = q*theta - Fraction(1-e,2)
            dist = min(arg-arg.__floor__(),arg.__ceil__()-arg)
            margins.append(dist)
    # |sin(pi*x)| >= 2*dist(x,Z); each signed binomial evaluation, with
    # entries normalized to sin(theta)^b cos(theta)^(q-b), is >= 1/(2Q).
    assert min(margins)>=Fraction(1,4*Q)
    return min(margins)

def check_transfer(q):
    L=q*(q+1)
    def retained(i,j,k,m):
        return m and 2*i+j+k<=q

    @cache
    def one(a,b,c):
        return tuple(((i,j,k),m) for i,j,k,m in (
            (a-1,b+1,c+1,a),(a,b-1,c+1,b),(a+1,b-1,c+1,b),
            (a,b+1,c-1,c),(a+1,b+1,c-1,c),(a,b+1,c,1)
        ) if retained(i,j,k,m))

    def two(a,b,c):
        out=Counter()
        for u,m in one(a,b,c):
            for v,h in one(*u):
                out[v]+=m*h
        for i,j,k,m in (
            (a-1,b+2,c,a),(a,b+2,c,a),(a-1,b,c+2,a),(a,b,c+2,a),
            (a,b,c,b+c),(a+1,b,c,2*(b+c)),(a+2,b,c,b+c),
            (a,b,c+2,b),(a,b+2,c,c),(a,b,c+1,1),(a+1,b,c+1,1),(a,b+2,c,1)
        ):
            if retained(i,j,k,m):
                out[i,j,k]+=m
        return out

    # Numerators of normalized maps are (q+1)T1 and 2T2, denominator L.
    R=[[sum((-1)**j*comb(b,j)*comb(q-b,k-j)
            for j in range(max(0,k-q+b),min(b,k)+1))
        for k in range(q+1)] for b in range(q+1)]
    count=0
    peak=0
    for a in range(q//2+1):
        for h in range(q-2*a+1):
            for b in range(h+1):
                c=h-b
                count+=1
                for r,A in (
                    (1,{v:m*(q+1) for v,m in one(a,b,c)}),
                    (2,two(a,b,c))
                ):
                    peak=max(peak,sum(A.values()))
                    assert sum(A.values())<=8*L
                    # A transition either stays within (a,h) or increases
                    # a+h. Thus a path strictly increases at most q times.
                    assert all((i,j+k)==(a,h) or i+j+k>a+h for i,j,k in A)
                    same=sum(m for (i,j,k),m in A.items() if (i,j+k)==(a,h))
                    assert same==((q+1)*h if r==1 else h*(h+1))
                    if h<q:
                        assert q*same<=(q-1)*L
                        # For ANY next block, one can lower a, then raise h
                        # to q. A path reaches the core within q steps with
                        # normalized mass at least L^(-q).
                        if a:
                            v=(a-1,b+1,c+1) if r==1 else (a-1,b+2,c)
                        else:
                            v=(0,b+(r==1),c+(r==2))
                        assert A.get(v,0)>=1
                    else:
                        for k in range(q+1):
                            ev=(q+1)*(q-2*k) if r==1 else (q-2*k)**2+q
                            assert sum(m*R[j][k] for (_,j,_),m in A.items())==ev*R[b][k]
                            if 0<k<q:
                                assert q*abs(ev)<=(q-1)*L
    one.cache_clear()
    return count,Fraction(peak,L)

# The bounds use only the verified transition identities, also symbolic
# in q. For clarity, if alpha=1-1/Q, the normalized mass of paths of
# ANY length is at most sum_{j=0}^Q [8/(1-alpha)]^j <= (8Q+1)^Q:
# sum the waiting times before the j strict rank increases. Paths still
# outside the core after m steps have mass <= (16Q+1)^Q * lambda^m,
# lambda=1-1/(2Q), by the same calculation after division by lambda.
# After k compatible steps on the core the two extremal Fourier modes
# add, and the remaining Fourier error is at most 2^Q*(1-1/Q)^k.
# At time m at least L^(-q) mass is already in the core. Hence after
# m+k blocks the strictly positive contribution beats ALL transient error.
seen={}
for d in (2,3,4,5,6,7,8,10,12,16):
    for e in (0,1):
        Q=2*d+2*e
        margin=angles(d,e)
        for q in (Q,Q-1):
            if q not in seen:
                seen[q]=check_transfer(q)
        k,m=bound(Q)
        print("d,e",d,e,"angular margin/pi",margin,
              "core/transient steps",k,m,"all-word threshold",k+m,flush=True)
print("Distinct q checked:",sorted(seen))
print("Total truncated states checked for BOTH block operators:",sum(n for n,v in seen.values()))
print("Largest exact normalized row sum:",max(v for n,v in seen.values()),"vs bound 8")
```
