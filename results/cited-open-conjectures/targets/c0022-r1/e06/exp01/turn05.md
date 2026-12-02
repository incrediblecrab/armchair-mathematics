```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import gcd
from time import monotonic
import sympy as sp

# Reconstruct a catalogue slice without catalogue files: ALL association
# schemes on Z/n admitting translations as automorphisms, not merely the
# orbitals of selected affine groups. Use the Schur multiplier theorem:
# every unit mod n permutes the basic sets of a cyclic Schur ring.
start = monotonic()
total = Counter()
sources = defaultdict(list)

def bits(v):
    while v:
        t = v & -v
        yield t.bit_length()-1
        v -= t

class Budget(Exception):
    pass

def screen(n):
    U = tuple(i for i in range(1,n) if gcd(i,n)==1)
    one = frozenset([1])
    subgroups = [one]
    seen = {one}
    cyclic = {}
    for u in U:
        t,H = u,{1}
        while t not in H:
            H.add(t)
            t = t*u%n
        cyclic[u] = H
    for H in subgroups:
        for u in U:
            if u in H: continue
            K = frozenset(a*b%n for a in H for b in cyclic[u])
            if K not in seen:
                seen.add(K)
                subgroups.append(K)

    # The nonzero U-orbits are the gcd strata. In any U-invariant
    # partition, a stratum maps onto one orbit of cells, isomorphic to U/K.
    # Strata sharing that cell orbit may be aligned by arbitrary coset shifts.
    shell = sorted({gcd(i,n) for i in range(1,n)})
    m = len(shell)
    opt = [[] for _ in shell]
    for K in subgroups:
        q = len(U)//len(K)
        if q>11: continue
        cosets = sorted({tuple(sorted(u*a%n for a in K)) for u in U})
        reps = [min(z) for z in cosets]
        assert reps[0]==1
        eligible = [i for i,a in enumerate(shell)
                    if all(u in K for u in U if u*a%n==a)]
        phases = {}
        for i in eligible:
            a = shell[i]
            phases[i] = [tuple(sum(1<<v for v in {a*s*u%n for u in C})
                               for C in cosets) for s in reps]
        for j,i in enumerate(eligible):
            rest = eligible[j+1:]
            for sz in range(len(rest)+1):
                for tail in combinations(rest,sz):
                    mask = (1<<i) | sum(1<<v for v in tail)
                    for shifts in product(range(q),repeat=sz):
                        cells = list(phases[i][0])
                        for v,s in zip(tail,shifts):
                            cells = [x|y for x,y in zip(cells,phases[v][s])]
                        opt[i].append((mask,tuple(cells)))

    full = (1<<n)-1
    w = (n+1).bit_length()+1
    mod = (1<<(w*n))-1
    digit = (1<<w)-1

    @lru_cache(None)
    def packed(B):
        return sum(1<<(w*i) for i in bits(B))
    def conv(B,C):
        # Base-2^w circular convolution, with no possible coefficient carry.
        return packed(B)*packed(C)%mod
    @lru_cache(maxsize=32768)
    def ties(B):
        z = 0
        while B:
            t = B & -B
            B -= t
            z |= B << (n*(t.bit_length()-1))
        return z
    allpairs = ties(full)
    @lru_cache(maxsize=65536)
    def distinguishes(B,C):
        v = conv(B,C)
        by_value = {}
        for i in range(n):
            a = v & digit
            v >>= w
            by_value[a] = by_value.get(a,0) | 1<<i
        same = 0
        for X in by_value.values(): same |= ties(X)
        return allpairs ^ same

    @lru_cache(None)
    def negative(B):
        return sum(1<<(-i%n) for i in bits(B))
    def sumset(A,B):
        if A.bit_count()>B.bit_count(): A,B = B,A
        v = 0
        for i in bits(A): v |= B<<i
        return (v&full) | (v>>n)
    @lru_cache(None)
    def classify(S):
        # For a symmetric adjacency union, convolution with S counts the
        # neighbors in each candidate layer. These are precisely the summed
        # intersection numbers, evaluated on the actual realized relations.
        assert negative(S)==S and not S&1
        L = [1]
        visited = 1
        while visited!=full:
            Z = sumset(L[-1],S) & ~visited
            if not Z: return "disconnected",-1,None
            visited |= Z
            L.append(Z)
        d = len(L)-1
        if d<5: return "short",d,None
        V = [conv(B,S) for B in L]
        b,c = [],[]
        for j,B in enumerate(L):
            p = next(bits(B))
            vals = []
            for t in range(max(j-1,0),min(j+2,d+1)):
                v = V[t]
                a = (v>>(w*p)) & digit
                if any(((v>>(w*i)) & digit)!=a for i in bits(B)):
                    return "nonDR",d,None
                vals.append(a)
            if j<d: b.append(vals[-1])
            if j>0: c.append(vals[0])
        return "DR",d,(tuple(b),tuple(c))

    C = Counter()
    found = {}
    def check(cells):
        r = 1+len(cells)
        if r<6: return
        C["unit_invariant_partitions"] += 1
        if C["unit_invariant_partitions"]%256==0 and monotonic()-start>235:
            raise Budget()
        E = 0
        for B in cells: E |= ties(B)
        for i,B in enumerate(cells):
            for A in cells[:i+1]:
                if E & distinguishes(min(A,B),max(A,B)): return
        C["schemes"] += 1
        assert all(negative(B) in cells for B in cells)
        # A P-polynomial ordering exists iff one symmetric basic relation
        # connects with diameter r-1: every distance must then be one cell.
        if any(negative(B)==B and classify(B)[1]==r-1 for B in cells):
            C["metric"] += 1
            return
        C["nonmetric"] += 1
        unions = [(0,0)]
        for B in cells:
            T = negative(B)
            if T<B: continue
            a = 1+(B!=T)
            unions += [(S|B|T,t+a) for S,t in unions if t+a<=r-5]
        for S,t in unions[1:]:
            status,d,array = classify(S)
            C["unions"] += 1
            C[status] += 1
            if status!="DR": continue
            if t>1: C["DR_merged_adjacency"] += 1
            # Prefer a witness that actually merges adjacency relations.
            if array not in found or t>found[array][0]:
                found[array] = (t,n,r,tuple(tuple(bits(B)) for B in cells),
                                tuple(bits(S)))

    def visit(todo,cells):
        if not todo:
            check(cells)
            return
        i = (todo&-todo).bit_length()-1
        for mask,v in opt[i]:
            if mask&todo!=mask or len(cells)+len(v)+(mask!=todo)>11: continue
            visit(todo^mask,cells+v)
    visit((1<<m)-1,())
    for array,witness in found.items(): sources[array].append(witness)
    total.update(C)
    print(n, "invariant partitions/schemes/nonmetric/unions/disconnected/short/nonDR/DR/DR-merged",
          *(C[k] for k in ("unit_invariant_partitions","schemes","nonmetric","unions",
                           "disconnected","short","nonDR","DR","DR_merged_adjacency")),
          flush=True)

finished = []
for n in range(6,39):
    if monotonic()-start>230: break
    try:
        screen(n)
    except Budget:
        print("Time cutoff inside order",n,"excluded from all totals",flush=True)
        break
    finished.append(n)

def certificate(b,c):
    x = sp.Symbol("x")
    d,k = len(b),b[0]
    b,c = b+(0,), (0,)+c
    one = sp.Poly(1,x,domain=sp.QQ)
    lin = lambda a: sp.Poly(x-a,x,domain=sp.QQ)
    u = [one,lin(0).mul_ground(sp.Rational(1,k))]
    prev,chi = one,lin(0)
    for j in range(1,d+1):
        p = lin(k-b[j]-c[j])
        prev,chi = chi,p*chi-b[j-1]*c[j]*prev
        if j<d: u.append((p*u[-1]-c[j]*u[-2]).mul_ground(sp.Rational(1,b[j])))
    iso = chi.intervals(eps=sp.Rational(1,10**5))
    assert len(iso)==d+1 and all(m==1 for _,m in iso)
    box = iso[-2][0]
    def delta(i,j):
        p = i*i*(one-u[j])-j*j*(one-u[i])
        l,h = box
        if l==h: return int(sp.sign(p.eval(l)))
        if p.is_zero or p.gcd(chi).count_roots(l,h): return 0
        while True:
            lo=hi=0
            for z in p.all_coeffs():
                v = lo*l,lo*h,hi*l,hi*h
                lo,hi = min(v)+z,max(v)+z
            if lo>0: return 1
            if hi<0: return -1
            l,h = chi.refine_root(l,h,eps=(h-l)/8)
    return (sp.factor(chi.as_expr()),box,
            [(i,delta(i,d-1),delta(i,d)) for i in range(d//2+1,d-1)],
            delta(d-1,d))

print("Complete orders:",finished,"aggregate:",dict(total),"distinct arrays:",len(sources))
for (b,c),ids in sorted(sources.items(),key=lambda z:(len(z[0][0]),z[0])):
    t,n,r,cells,S = max(ids)
    print("order",n,"array",b,c,"steps",S,"source rank",r,"basic relations merged",t,
          "exact certificate (charpoly,theta1 isolation,both signs,endpoint sign)",
          certificate(b,c))
if sources:
    print("One full scheme witness (merge count,n,rank,nonidentity difference sets,steps):",
          max(wit for v in sources.values() for wit in v))
```
