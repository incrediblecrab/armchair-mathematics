```python
from itertools import product, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from math import comb, gcd
import numpy as np

# Test the quaternary near miss with arbitrary replacements, including
# nonlocal ones and changes of quotient. In H=C4^9 x C4 x C7 keep three
# copies each of (e_i,0,1),(-e_i,1,1) on h=9-d clean axes.
# A quotient retaining these terms is identity mod 7; mod 4 it has form
# sum(clean coordinates) + alpha.dirty + 2*t, for some arbitrary alpha.
def test(d):
    h, M, L = 9-d, 28, 55
    K = L-6*h
    # Exact clean completion table. For EVERY nonzero clean target v and
    # every replacement length j considered, the quotient congruence is
    # sufficient. For v=0 there is exactly one extra condition mod 8.
    checked = 0
    for v in combinations_with_replacement(range(4), h):
        reach = [1,0,0,0]
        for x in v:
            nxt = [0]*4
            for b in range(4):
                a = (x+b)%4
                for t in range(4):
                    nxt[(t+b)%4] |= reach[t] << (a+b)
            reach = nxt
        for j,t in product(range(K+1),range(4)):
            k = M-j
            expected = (sum(v)+2*t-k)%4==0 if any(v) else (k-2*t)%8==0
            assert bool((reach[t]>>k)&1)==expected
            checked += 1

    # For replacement i write w_i for its d dirty coordinates and
    # u_i=1-2*t_i mod 8 (odd). For any subset with sum w=0, avoidance
    # first forces its clean target to vanish, hence sum u=0 mod 4.
    # Of the two lifts, sum u=4 mod 8 completes to 28, so sum u MUST be 0.
    # Conversely this is sufficient for some realization: assign clean
    # coordinates (u_i mod 4,0,...), take alpha=0 and t_i=(1-u_i)/2.
    # Thus the following small projection test is an exact equivalence.
    P = list(product(range(4),repeat=d))
    zero, first = P[0], (1,)+(0,)*(d-1)
    V = [first]+[w for w in P if w!=zero and w!=first]
    order = [4//gcd(4,*w) for w in V]
    perms = []
    for cols in product(P,repeat=d):
        images = [tuple(sum(x*a[i] for x,a in zip(w,cols))%4 for i in range(d))
                  for w in V]
        if zero not in images and len(set(images))==len(V):
            perms.append(tuple(V.index(w) for w in images))

    moves = []
    for w in V:
        shifts = Counter()
        for i,v in enumerate(P):
            j = P.index(tuple((x+y)%4 for x,y in zip(v,w)))
            shifts[j-i] |= 1<<i
        moves.append(shifts)
    @lru_cache(maxsize=32768)
    def shift(i,S):
        return sum(((S&mask)<<k if k>=0 else (S&mask)>>(-k))
                   for k,mask in moves[i].items())

    def solve(A,y,q):
        # Linear congruences over Z/4, including nonunit pivots.
        rows,cols = np.nonzero(A%2)
        if not len(rows):
            if not np.any(A):
                return None if np.any(y) else np.zeros(A.shape[1],dtype=int)
            assert q==4
            return None if np.any(y%2) else solve(A//2,y//2,2)
        i,j = int(rows[0]),int(cols[0])
        u = pow(int(A[i,j]),-1,q)
        row,rhs = A[i]*u%q,int(y[i])*u%q
        col = A[:,j]
        rest = solve(np.delete((A-col[:,None]*row)%q,j,axis=1),(y-col*rhs)%q,q)
        if rest is None:
            return None
        return np.insert(rest,j,(rhs-int(np.delete(row,j)@rest))%q)

    def tags(counts):
        active = [(w,c) for w,c in zip(V,counts) if c]
        W = np.array([w for w,c in active],dtype=int)
        cap = np.array([c for w,c in active],dtype=int)
        X = np.indices(tuple(cap+1),dtype=np.int16).reshape(len(cap),-1).T
        X = X[np.all((X@W)%4==0,axis=1)]
        J = X.sum(axis=1)
        assert not np.any(J%2)
        # Write u_i=1+2*b_i. Swapping two copies of a type in any
        # partially selected zero sum forces their b values to agree.
        # Otherwise only the total b for that type is constrained.
        partial = np.any((X>0)&(X<cap),axis=0)
        A = np.where(partial,X,X!=0)
        B = solve(A%4,(-J//2)%4,4)
        if B is None:
            return None
        seq = []
        for (w,c),b,p in zip(active,B,partial):
            bs = [int(b)]*c if p else [int(b)]+[0]*(c-1)
            seq.extend((w,1+2*x) for x in bs)
        return seq

    seen, stats = set(), Counter()
    found = None
    def visit(i,left,even,odd,counts,caps):
        nonlocal found
        if left==0:
            C = tuple(counts+[0]*(len(V)-i))
            if C in seen:
                return
            orbit = {tuple(C[j] for j in g) for g in perms}
            seen.update(orbit)
            stats["even-zero-only projected multisets"] += len(orbit)
            stats["GL orbits tested for odd tags"] += 1
            seq = tags(C)
            if seq is not None:
                found = seq
            return
        if i==len(V) or sum(caps[i:])<left:
            return
        lo = max(0,left-sum(caps[i+1:]))
        hi = min(left,caps[i])
        if i==0:
            lo = hi  # first primitive type has maximum primitive multiplicity
        for c in range(hi+1):
            if c>=lo:
                visit(i+1,left-c,even,odd,counts+[c],caps)
                if found is not None:
                    return
            even,odd = even|shift(i,odd),odd|shift(i,even)
            if odd&1:
                return

    # An order-o projected type cannot occur o+1 times: all o-subsets
    # would need tag sum 0 mod 8, forcing identical odd tags, impossible.
    # A zero projected term is impossible even once. A primitive projected
    # term must occur because the nonprimitive types have total cap < K.
    assert sum(o for o in order if o<4)<K
    for Amax in range(1,5):
        visit(0,K,1,0,[],[Amax if o==4 else o for o in order])
        if found is not None:
            break

    def indexed(seq):
        local = Counter({(0,zero,0):1})
        for w,u in seq:
            nxt = local.copy()
            for (j,v,s),ct in local.items():
                nxt[j+1,tuple((a+b)%4 for a,b in zip(w,v)),(s+u)%8] += ct
            local = nxt
        clean = {}
        for v in range(4):
            dp = Counter({(0,0):1})
            for x in (v,)+(0,)*(h-1):
                nxt = Counter()
                for b in range(4):
                    a = (x+b)%4
                    for (k,t),ct in dp.items():
                        nxt[k+a+b,(t+b)%4] += ct*comb(3,a)*comb(3,b)
                dp = nxt
            clean[v] = dp
        return sum(ct*clean[-s%4][M-j,((s-j)//2)%4]
                   for (j,w,s),ct in local.items() if w==zero)

    print("d,h,replacements",d,h,K,"clean profile checks",checked,dict(stats),flush=True)
    if found is None:
        baseline = []
        for i in range(d):
            w = tuple(int(i==j) for j in range(d))
            baseline += [(w,1)]*3+[(tuple(-a%4 for a in w),7)]*3
        N = indexed(baseline)
        assert N==0 and 6*h+len(baseline)==L-1
        print("sharp common-fiber maximum retaining the clean pairs:",L-1,
              "required",L,"indexed N_28 at maximum",N,flush=True)
    else:
        N = indexed(found)
        assert N==0 and len(found)+6*h==L
        # Translate by the first clean positive term and drop its forced
        # coordinate; the other eight coordinates and t identify ker(pi).
        G = []
        for i in range(h):
            w = tuple(int(i==j) for j in range(9))
            G += [(w[1:]+(0,))]*3+[(tuple(-a%4 for a in w[1:])+(1,))]*3
        G.extend((0,)*(h-1)+w+(((1-u)//2)%4,) for w,u in found)
        print("COUNTEREXAMPLE C4^9, length",len(G),"multiplicities",dict(Counter(G)),
              "indexed N_28",N,flush=True)

for d in (1,2):
    test(d)
```
