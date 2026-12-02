```python
from itertools import product
from math import comb, gcd

# Puncture d entire pairs of the length-(L-1) core, rather than deleting
# one term. Work in H=C_n^r x C_n x C_m, m=2n-1. The r-d clean pairs are
# (e_i,0,1), (-e_i,1,1), each with multiplicity n-1. Replace the punctured
# pairs by arbitrary terms (w,t,1) supported on the d punctured axes.
#
# A quotient retaining the clean pairs is identity mod m and, mod n,
# is sum(clean coordinates)+alpha.w+2*t. Do NOT assume all alpha_j=1:
# some choices need not be equivalent under a change of the dirty basis.
# For odd n, however, changing t by a linear form times 1/2 leaves every
# clean term fixed and normalizes arbitrary alpha. For n=4, a primitive
# alpha is equivalent to (0,...,0,1); a nonprimitive alpha cannot give
# alpha.w+2*t=1. Thus it suffices to normalize alpha.w=sum(w).
#
# Map each local term to (w_1,...,w_{d-1}, v=1-2*t mod 2n) in the
# small group K=C_n^{d-1} x C_{2n}; w_d=v-sum(w_i) mod n. The alphabet
# is EXACTLY all odd-v elements. A local subset can be completed using
# clean pairs iff its K-sum is Z=(0,...,0,n), provided its length j
# satisfies 0<=M-j<=2*(r-d)*(n-1). This holds for every subset tested.
# Indeed the required number of clean pairs is (M-j)/2, whose mod-n
# value cancels the local t-sum. Thus there are no approximations here.

def search(n,d):
    r,m = 2*n+1,2*n-1
    M,L = n*m,2*n*m-1
    k = 2*d*(n-1)+1
    Q = (r-d)*(n-1)
    assert k<=M and M<=2*Q and 2*Q+k==L
    P,B = 2*n, n**(d-1)
    width = P*B
    mask = (1<<width)-1
    Z = 1<<n
    alphabet = [(x,v) for x in range(B) for v in range(1,P,2)]
    # d<=2 here, so x is a single cyclic coordinate or identically zero.
    perms = {}
    for a in alphabet:
        x,v = a
        high = sum(((1<<v)-1)<<(P*i+P-v) for i in range(B))
        perms[a] = (x*P, v, mask^high, high)
    def shift(S,a):
        off,v,lo,hi = perms[a]
        S = ((S&lo)<<v) | ((S&hi)>>(P-v))
        return (((S<<off)&mask) | (S>>(width-off))) if off else S

    # Direct integer coefficient computation in K, refined by local
    # subset length. Each successful choice of clean pair counts has
    # product of binomial squares, not just one way to choose the pairs.
    def indexed(terms):
        coeff = {(0,0,0):1}
        for x,v in terms:
            new = coeff.copy()
            for (j,a,b),cnt in coeff.items():
                key = (j+1,(a+x)%B,(b+v)%P)
                new[key] = new.get(key,0)+cnt
            coeff = new
        clean = [1]
        for _ in range(r-d):
            nxt = [0]*(len(clean)+n-1)
            for i,c in enumerate(clean):
                for b in range(n):
                    nxt[i+b] += c*comb(n-1,b)**2
            clean = nxt
        return sum(cnt*clean[(M-j)//2] for (j,x,v),cnt in coeff.items()
                   if x==0 and v==n)

    # A sharp lower example: the d discarded pairs themselves.
    # In K they are opposite, with v=1 and -1, respectively.
    baseline = []
    for i in range(d):
        x = int(d==2 and i==0)
        baseline += [(x,1)]*(n-1)+[((-x)%B,P-1)]*(n-1)
    assert len(baseline)==k-1 and indexed(baseline)==0
    calls = leaves = 0

    def solve(fixed,caps):
        nonlocal calls,leaves
        S = 1
        for a in fixed:
            S |= shift(S,a)
            if S&Z:
                return None
        def rec(S,left,options,prefix):
            nonlocal calls,leaves
            calls += 1
            if left==0:
                leaves += 1
                return prefix
            # Individual allowable multiplicities can only decrease when
            # other terms are inserted. Their sum gives a safe pruning bound.
            valid = []
            for a,limit in options:
                U = S
                powers = [S]
                for _ in range(min(limit,left)):
                    U |= shift(U,a)
                    if U&Z:
                        break
                    powers.append(U)
                if len(powers)>1:
                    valid.append((a,powers))
            capacity = sum(len(p)-1 for _,p in valid)
            if capacity<left:
                return None
            # Branch on the term with most copies available.
            i = max(range(len(valid)),key=lambda i:len(valid[i][1]))
            a,powers = valid.pop(i)
            rest = [(b,len(p)-1) for b,p in valid]
            low = max(0,left-(capacity-len(powers)+1))
            for h in range(len(powers)-1,low-1,-1):
                ans = rec(powers[h],left-h,rest,prefix+[a]*h)
                if ans is not None:
                    return ans
            return None
        return rec(S,k-len(fixed),caps,list(fixed))

    found = None
    for A in range(n-1,0,-1):
        # n copies of any odd-v term sum to Z. Normalize a term of
        # greatest multiplicity A. For n=4 the automorphism
        # (x,v)->(x+c*v,u*v), u odd, is transitive on odd-v elements.
        # For odd prime n, use GL_d(F_n) on (x,v mod n), fixing parity.
        if n==4 or d==1:
            a = (0,1)
            found = solve([a]*A,[(b,A) for b in alphabet if b!=a])
        else:
            a,b = (1,n),(0,1)
            line = [g for g in alphabet if g[1]==n and g!=a]
            off = [g for g in alphabet if g[1]!=n and g!=b]
            # Bmax=0 is the rank-one case. Otherwise an independent term
            # of highest remaining multiplicity normalizes to b, fixing a.
            for Bmax in range(A,-1,-1):
                found = solve([a]*A+[b]*Bmax,
                              [(g,A) for g in line]+[(g,Bmax) for g in off if Bmax])
                if found is not None:
                    break
        if found is not None:
            break

    if found is None:
        print("n,d",n,d,"target",k,"exact max local size",k-1,
              "max strict size in common fiber",L-1,"required",L,
              "indexed N_M at optimum",indexed(baseline),"DFS nodes",calls,flush=True)
    else:
        assert len(found)==k and indexed(found)==0
        # Turn the H fiber into explicit C_n^r coordinates. Translate by
        # the first clean positive site b. In the kernel, drop the first
        # clean w-coordinate, which is forced by the others and by t.
        terms = []
        for i in range(r-d):
            a = tuple(int(i==j) for j in range(r))
            terms += [(a,0)]*(n-1)+[(tuple(-v%n for v in a),1)]*(n-1)
        for x,v in found:
            w = ((x,(v-x)%n) if d==2 else (v%n,))
            terms.append(((0,)*(r-d)+w,((1-v)//2)%n))
        g = [w[1:]+(t,) for w,t in terms]
        from collections import Counter
        print("COUNTEREXAMPLE n,d,M,L",n,d,M,L,"local K terms",found,
              "C_n^r sequence with multiplicities",dict(Counter(g)),
              "indexed N_M",indexed(found),flush=True)

for n,d in product((3,4,5),(1,2)):
    search(n,d)
```
