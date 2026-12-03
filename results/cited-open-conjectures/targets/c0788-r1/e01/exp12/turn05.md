```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd
import numpy as np

# Close the two remaining small parameters by exact pair and triangle tests.
def small(b):
    n, h = 3*b+1, 2*b+1
    q = n*n
    X, Y = np.divmod(np.arange(q, dtype=np.int32), n)
    neg = (-X % n)*n + (-Y % n)
    def offset(d,e):
        return 3*(d*(b+1)*b//2 + e*b*(b-1)//2)
    def base(d,e):
        c = offset(d,e)
        return tuple(sorted([(j*d%n)*n+1 for j in range(b+1)]
                            + [((c+j*e)%n)*n+2 for j in range(b)]))
    bases = {}
    for d in range(n):
        for e in range(n):
            if n//gcd(d,n) >= b+1 and n//gcd(e,n) >= b:
                bases.setdefault(base(d,e),(d,e))
    left, reps = set(bases), []
    while left:
        key = min(left,key=bases.get)
        d,e = bases[key]
        reps.append((d,e))
        for r in range(n):
            if gcd(r,n)!=1:
                continue
            for j in range(b+1):
                s = -r*j*d
                left.discard(tuple(sorted(((r*(z//n)+s*(z%n))%n)*n+z%n for z in key)))

    def flags(d,e):
        f = np.zeros(q,dtype=np.uint32)
        def T(L,k,step):
            a = k*(k-1)//2
            return np.unique((np.arange(a,a+k*(L-k)+1)*step)%n)
        D = [T(b+1,k,d) for k in range(b+1)]
        E = [T(b,k,e) for k in range(b+1)]
        for k in range(1,b+1):
            for j in range(k+1):
                i = k-j
                xx = np.unique((D[i][:,None]+E[j]+offset(d,e)*j)%n)
                f[n*xx+i+2*j] |= 1<<k
        assert tuple(np.flatnonzero(f&2)) == base(d,e)
        return f
    fs = [flags(*de) for de in reps]
    common = np.bitwise_and.reduce(fs)
    classes = [(u,v,r,s) for u in range(n) for v in range(n) if gcd(u,v,n)==1
               for r in range(2) for s in range(2) if (r*v-s*u)%2==1]
    U,V,R,S = np.array(classes,dtype=np.int32).T
    pc = np.empty((q,len(classes)),dtype=np.uint16)
    for z in range(q):
        pc[z] = ((R*X[z]+S*Y[z])%2)*n + (U*X[z]+V*Y[z])%n
    @lru_cache(None)
    def lifts(cid):
        u,v,a,c = classes[cid]
        return [(r,s,u,v) for r in range(a,n,2) for s in range(c,n,2)
                if gcd(r*v-s*u,n)==1]
    def order(f):
        return sorted(map(int,np.flatnonzero(f)),
                      key=lambda z:(bool(int(f[z])&2),int(f[z]).bit_count()),reverse=True)
    orders = [order(f) for f in fs]
    commonorder = order(common)
    def sieve(ids,cb,f,zs):
        for start in range(0,len(zs),12):
            if not len(ids): break
            Z = np.array(zs[start:start+12])
            ids = ids[~np.any(cb[pc[np.ix_(Z,ids)]] & f[Z,None],axis=0)]
        return ids
    def bits(a): return sum(1<<int(z) for z in a)
    def count(points):
        assert len(set(points))==len(points)==2*n+1
        dp = np.zeros((n+1,n,n),dtype=object)
        dp[0,0,0] = 1
        for i,z in enumerate(points):
            k = min(i+1,n)
            dp[1:k+1] += np.roll(dp[:k], divmod(int(z),n), axis=(1,2))
        return int(dp[n,0,0])
    pairs = triangles = 0
    for ia,fa in enumerate(fs):
        ban = (fa&2).copy()
        for k in range(1,b+1):
            mask = sum(1<<l for l in (b-k,b+1-k) if 1<=l<=b)
            ban[neg[np.flatnonzero(fa & (1<<k))]] |= mask
        cb = np.bitwise_and.reduce(ban.reshape(n//2,2,n),axis=0).ravel()
        ids = sieve(np.arange(len(classes)),cb,common,commonorder)
        mates = {}
        for ib,f in enumerate(fs):
            ids2 = sieve(ids,cb,f,orders[ib])
            if not len(ids2): continue
            mats = np.array([m for c in ids2 for m in lifts(int(c))],dtype=np.int32)
            zs = orders[ib]
            for start in range(0,len(zs),12):
                if not len(mats): break
                Z = np.array(zs[start:start+12])
                r,s,u,v = mats.T
                x,y = X[Z,None],Y[Z,None]
                image = ((r*x+s*y)%n)*n + (u*x+v*y)%n
                mats = mats[~np.any(ban[image] & f[Z,None],axis=0)]
            for r,s,u,v in mats:
                P = ((r*X+s*Y)%n)*n + (u*X+v*Y)%n
                key = tuple(sorted(map(int,P[np.flatnonzero(f&2)])))
                if key in mates: continue
                pos,minus = [0],[0]
                for k in range(1,b+1):
                    Z = P[np.flatnonzero(f & (1<<k))]
                    pos.append(bits(Z))
                    minus.append(bits(neg[Z]))
                mates[key] = (pos,minus)
        pairs += len(mates)
        for (x,(A,_)),(y,(B,C)) in combinations(mates.items(),2):
            if A[1]&B[1] or any(A[k]&C[l] for k in range(1,b+1)
                                  for l in (b-k,b+1-k) if l>=1): continue
            triangles += 1
            points = base(*reps[ia])+x+y
            c = count(points)
            if not c:
                print("COUNTEREXAMPLE",b,sorted(divmod(z,n) for z in points),
                      "exact zero-sum n-subset count",c,flush=True)
                raise SystemExit
    points = tuple((z//n)*n + (t*(z%n))%n for t in (1,-1,3) for z in base(1,1))
    print("b,n,first representatives,normalized mates,compatible triangles,specimen count:",
          b,n,len(reps),pairs,triangles,count(points),flush=True)

for b in (9,11):
    small(b)

# Uniform tail certificate for all b>=403. Write N=n/2, M=(r,s;u,v),
# m=gcd(u,N). If all four row counts of two atoms are >=4 and total b,
# each selected row's index-sum width is at least 4(b-4)>=n-1. Thus each
# atom attains all even horizontal sums (all sums if either step is a unit).
# Choose even heights 2a,2t. Four counts >=4 summing to b are possible iff
# a,t>=6, (b+8)/2 <= a+t <= b-4: the two count intervals for the atoms
# are [a+2,2a-4] and [t+2,2t-4]. A b-sum follows if a+vt=0 mod m:
# even x in the second atom sweeps exactly a height class mod 2m, and the
# first atom cancels the resulting even horizontal sum.
#
# For N>=605, [7N/20,13N/20] lies inside the admissible sum interval.
# With alpha=((1-v) mod N)/N, the following finite rational cover finds
# t in [6,180] with {t*alpha} in [7/20,13/20], outside four short arcs.
# Then s=N*{t*alpha}, a=s-t>=6, and a+vt=0 even mod N.
lo,hi,eps = F(7,20),F(13,20),F(1,100)
arcs = [(F(0),eps),(F(1)-eps,F(1))]
arcs.extend((F(r,3)-eps,F(r,3)+eps) for r in (1,2))
def gaps(arcs):
    end, out = F(0), []
    for x,y in sorted(arcs):
        if x>end: out.append((end,x))
        end = max(end,y)
    if end<1: out.append((end,F(1)))
    return out
for T in range(6,181):
    arcs.extend(((j+lo)/T,(j+hi)/T) for j in range(T))
    if not gaps(arcs): break
print("exact rational slope cover: maximum t, input intervals, uncovered intervals:",
      T,len(arcs),gaps(arcs),flush=True)
assert not gaps(arcs)
assert 605*(lo-F(1,3)) >= F(23,6) and 605*(F(2,3)-hi) >= F(13,3)
assert 605*lo-T >= 6

# Third-arcs: delta=alpha-r/3 cannot vanish since 3 does not divide N.
# Choose t in [18,20] with rt=1 mod 3 for positive delta, 2 for negative.
# The resulting sum moves toward the middle by t*N*|delta| in
# [18/3,20*N/100], enough to meet the true endpoints N/3+23/6, 2N/3-13/3.
assert F(18,3) >= max(F(23,6),F(13,3))
assert 605*(F(1,3)-20*eps) >= max(F(23,6),F(13,3))
assert 605*F(1,3)-20 >= 6
# End arcs: let w be the centered residue of 1-v. For 2<=|w|<=N/100
# take t=floor(N/(2|w|)); s=wt mod N lies in [.49N,.51N] and t<=N/4.
# For w=-1 take t=floor(2N/5), s=N-t. For w=1 invertibility forces m=1.
# For w=0 and m<N choose t=6 and s a multiple of m in [lo*N,hi*N]:
# m=N/2 or m<=N/4, since 3 does not divide N.
assert lo <= F(49,100) <= F(51,100) <= hi and 605*(F(49,100)-F(1,4))>=6
assert lo <= F(3,5) and 605*(hi-F(3,5))>=1 and 605*F(1,5)>=6
assert hi-lo>=F(1,4)
# Only m=N, v=1 mod N remains: M has u=N*U, v=1+N*V, U,V bits.
# Two all-even atoms collide on the short row (2b>N even-x sites at y=2).
# Otherwise normalize at an atom A having a unit step. For each mate B,
# if V=1, use 5 long and 4 short in B (height 13), choosing even x; if
# V=0 and U*d_B is odd, use the same counts with odd x (d_B is a unit).
# In both cases the image has height 13+N. In A use (b-11)/2 long and
# (b-7)/2 short, height N-13, with arbitrary horizontal sum. This is a
# b-sum. Otherwise B's whole long progression is at height 1, so a triple
# would put 3(b+1)>n distinct points on that row.
print("tail: all slope-cover gaps and endpoint inequalities verified",flush=True)
```
