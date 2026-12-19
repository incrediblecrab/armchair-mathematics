```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import lcm

def screen(h, r):
    H = 1 << h
    n = 2*H
    K = 4*n
    G = list(product(range(H), range(H), range(2)))
    order = len(G)
    perms, cycles, types, chars = [], [], [], []
    for a,b,c in G:
        p = tuple(2*((i//2)^a) + ((i&1)^c^((b&(i//2)).bit_count()&1))
                  for i in range(n))
        perms.append(p)
        cy, seen = [], set()
        for i in range(n):
            if i not in seen:
                mask = 0
                while i not in seen:
                    seen.add(i)
                    mask |= 1<<i
                    i = p[i]
                cy.append(mask)
        cycles.append(cy)
        types.append(tuple(sorted(C.bit_count() for C in cy)))
        ab = H*a+b
        chars.append([(-1)**((j&ab).bit_count()&1) for j in range(H*H)]
                     + [H*(-1)**c if ab==0 else 0])
    assert len(set(perms)) == order and lcm(*(lcm(*L) for L in types)) == 4

    @cache
    def det(L):
        v = [1]
        for ell in L:
            v = [a-b for a,b in zip(v+[0]*ell, [0]*ell+v)]
        return tuple(v)

    @cache
    def part(L):
        v = [1]+[0]*(r*K)
        for ell in L:
            for j in range(ell,len(v)):
                v[j] += v[j-ell]
        return v

    def numerator(F,L):
        v = list(F)
        for ell in L:
            for k in range(K,4*ell-1,-1):
                v[k] -= v[k-4*ell]
        return tuple(v)

    @cache
    def base_trace(L):
        p = part(L)
        F = [sum(x*p[r*m-(m+1)*j] for j,x in enumerate(det(L))
                 if x and (m+1)*j<=r*m) for m in range(K+1)]
        return numerator(F,L)

    @cache
    def loss_trace(L,I):
        J = list(L)
        for ell in I:
            J.remove(ell)
        x,y = part(I),part(tuple(J))
        F = [0]
        for s in range(K):
            F.append(F[-1]+x[s]*y[s])
        return numerator(F,L)

    def project(terms):
        # For an orbit loss, Frobenius reciprocity lets us average over
        # the stabilizer of one corner instead of summing over the orbit.
        batches = defaultdict(list)
        for i,poly in terms:
            batches[poly].append(i)
        den = sum(map(len,batches.values()))
        mult = []
        for j in range(H*H+1):
            v = [0]*(K+1)
            for poly,indices in batches.items():
                w = sum(chars[i][j] for i in indices)
                if w:
                    v = [x+w*y for x,y in zip(v,poly)]
            assert all(x%den == 0 for x in v)
            mult.append([x//den for x in v])
        return mult

    orbit_of, reps, sizes, stabs = {}, [], [], []
    for points in combinations(range(n),r):
        B = sum(1<<i for i in points)
        if B in orbit_of:
            continue
        i = len(reps)
        images = [sum(1<<p[u] for u in points) for p in perms]
        orb = set(images)
        stab = [g for g,v in enumerate(images) if v==B]
        assert len(orb)*len(stab)==order
        for C in orb:
            orbit_of[C] = i
        reps.append(B)
        sizes.append(len(orb))
        stabs.append(stab)

    near = []
    for B in reps:
        near.append({orbit_of[B^(1<<i)^(1<<j)]
                     for i in range(n) if B>>i&1
                     for j in range(n) if not B>>j&1})
    valid = [i for i,A in enumerate(near) if i not in A]
    adj = [sum(1<<j for j,v in enumerate(valid) if v in near[i]) for i in valid]
    assert all((adj[i]>>j&1)==(adj[j]>>i&1)
               for i in range(len(adj)) for j in range(i))

    base = project((i,base_trace(L)) for i,L in enumerate(types))
    weights = []
    for i in valid:
        B = reps[i]
        terms = []
        for g in stabs[i]:
            cy = cycles[g]
            assert all((B&C) in (0,C) for C in cy)
            I = tuple(sorted(C.bit_count() for C in cy if B&C))
            terms.append((g,loss_trace(types[g],I)))
        weights.append(project(terms))

    def optimum(w):
        A = sum(1<<i for i,x in enumerate(w) if x>0)
        @cache
        def best(S):
            if not S:
                return 0,0
            ids = [i for i in range(len(w)) if S>>i&1]
            v = max(ids,key=lambda i:(S&adj[i]).bit_count())
            if not S&adj[v]:
                return sum(w[i] for i in ids),S
            comp = 1<<v
            frontier = comp
            while frontier:
                bit = frontier & -frontier
                frontier ^= bit
                new = adj[bit.bit_length()-1] & S & ~comp
                comp |= new
                frontier |= new
            if comp != S:
                x,B = best(comp)
                y,C = best(S^comp)
                return x+y,B|C
            B = S^(1<<v)
            x,C = best(B & ~adj[v])
            return max(best(B),(x+w[v],C|(1<<v)))
        answer = best(A)
        best.cache_clear()
        return answer

    top = max(k for row in base for k,x in enumerate(row) if x)
    core = [None,None]
    least, optimized = None, 0
    for ch,row in enumerate(base):
        for k,bv in enumerate(row):
            w = [v[ch][k] for v in weights]
            ub = sum(x for x in w if x>0)
            gap = bv-ub
            if gap<0:
                optimized += 1
                opt,sel = optimum(w)
                gap = bv-opt
                if gap<0:
                    print("CANDIDATE",h,r,"k",k,"char",ch,"multiplicity",gap,
                          "deleted orbit reps",[hex(reps[i]) for j,i in enumerate(valid)
                                                if sel>>j&1],flush=True)
                    return
            least = gap if least is None else min(least,gap)
            if 5<=k<=top-4:
                j = int(ch==H*H)
                item = (gap,k,ch,bv,ub)
                if core[j] is None or item<core[j]:
                    core[j] = item
    print("h,r",h,r,"raw orbits",len(reps),"eligible by size",
          sorted(Counter(sizes[i] for i in valid).items()),
          "conflict edges",sum(A.bit_count() for A in adj)//2,
          "uncut top",top,"pairs",(H*H+1)*(K+1),
          "needed optimization",optimized,"global lower bound",least,
          "core (bound,k,char,uncut,sum-positive)",core,flush=True)

# Complementation gives rank n-r from rank r. Rank 1 is a simplex
# and transitivity rules out any nonempty proper deletion there.
for h,r in [(2,2),(3,2),(3,5),(3,6),(3,7),(3,8)]:
    screen(h,r)
```
