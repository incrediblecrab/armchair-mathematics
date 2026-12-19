```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, prod

def step(n, i):
    return n[:i] + (n[i]+1,) + n[i+1:]

@cache
def delta(n):
    return prod(v-u for u,v in combinations(n,2))

@cache
def A(n,h):
    return sum((v-h)*delta(step(n,i)) for i,v in enumerate(n) if v>h)

def distinct_tail(n,h,g):
    # After the first (largest) of three distinct thresholds, n is the
    # actual endpoint vector. Do not divide by Delta at a collision.
    return (sum((v-g)*(A(step(n,i),h)-2*delta(step(n,i)))
                for i,v in enumerate(n) if v>g)
            - A(n,h) + delta(n))

stats=Counter()
example={}
def test(J):
    r=len(J)
    D=comb(r,2)
    zero=(0,)*r
    E=tuple(step(zero,i) for i in range(r))

    @cache
    def W(k):
        # [b] (1+b)^D Delta(J+(1-b)k): one pair keeps its original gap.
        u,v=1,0
        for i,j in combinations(range(r),2):
            a=J[j]-J[i]
            z=a+k[j]-k[i]
            u,v=u*z,v*z+a*u
        return v

    for l,t in enumerate(J):
        e=E[l]
        base=W(e)
        assert base>=0
        if t<3:
            continue
        if t+1 not in J:
            assert W(step(e,l))>=0
            assert W(step(e,r-1))>=base
            stats["L2 noncollision maximal-column domination"]+=1
        else:
            u=l+1
            pair=W(step(e,u))
            K=pair+W(step(e,l))
            if t+2 not in J:
                assert K>=0
                if u==r-1:
                    assert K>=base
                else:
                    assert W(step(e,r-1))>=base
                stats["L2 isolated collision"]+=1
            else:
                # The two colliding particles are at p=t+1. Including the
                # particle at p+1 replaces their local resolvent by
                # (s+1)^2/[s(s-1)] = 1 - 1/s + 4/(s-1), s=z-p.
                # Residue at p is -pair/base. Sum of residues strictly to
                # its left is at most the number of particles on its left.
                assert base>0 and K==-pair
                right=sum(W(step(e,i)) for i in range(u+1,r))
                assert right >= pair+(r-l)*base
                stats["L2 triple-cluster residue bound"]+=1
                if "triple" not in example:
                    example["triple"]=(J,t,base,pair,right)
        for h,g in combinations(range(1,t),2):
            w=t-h
            d=t-g
            scalar=(sum(max(j-g,0)*(w+int(i==l))*W(step(e,i))
                        for i,j in enumerate(J)) - d*base)
            assert scalar>=0,(J,l,h,g,scalar)
            stats["L2 recombined low-column scalars"]+=1

    # L3: after a high mark on i the two smaller distinct thresholds act
    # by symmetric operators on n. At strict endpoints the proposed bound
    # is (F_g-1)(F_h-2)-1, F_h=A_h Delta / Delta.
    for i,t in enumerate(J):
        n=step(J,i)
        v=delta(n)
        for h,g in combinations(range(1,t-1),2):
            z=distinct_tail(n,h,g)
            if not v:
                assert z==0
                stats["L3 distinct: intermediate collision"]+=1
            else:
                bound=(A(n,g)-v)*(A(n,h)-2*v)-v*v
                assert z*v>=bound>=0,(J,i,h,g,z,bound)
                stats["L3 distinct: strict endpoint bound"]+=1

    # L3 with equal low thresholds h,h: fix the two low columns first.
    # An intermediate collision is resolved by either member of that pair;
    # if both resolutions are nonzero, their Vandermondes are opposites.
    for h,g in combinations(range(1,J[-1]),2):
        eligible=[i for i,t in enumerate(J) if t>h]
        for i,l in combinations(eligible,2):
            n=step(step(J,i),l)
            v=delta(n)
            base=(J[i]-h)*(J[l]-h)
            terms=[max(t-g,0)*(base+(base//(t-h) if a in (i,l) else 0))
                   *delta(step(n,a)) for a,t in enumerate(J)]
            stay=v*sum(max(J[a]-g,0)*(base//(J[a]-h)) for a in (i,l))
            assert sum(terms)>=stay
            if not v:
                nz=[z for z in terms if z]
                assert len(nz)<=2
                stats["L3 equal-low: intermediate collision"]+=1
            else:
                assert terms[-1]>=stay
                stats["L3 equal-low: maximal column pays stays"]+=1

tests=[J for r in range(2,9) for J in combinations(range(10),r)]
tests.extend(tuple(2+i+i//4 for i in range(r)) for r in (9,12,16))
for J in tests:
    test(J)
print("Column lists:",len(tests))
print("Exact all-rank-proof inequality checks:",sorted(stats.items()))
print("Triple example (J,t,W_l,W_lu,sum of right-column W_li):",example.get("triple"))
```
