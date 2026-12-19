```python
from collections import Counter
from functools import cache
from itertools import combinations, product

# Exhaust ALL Tutte witnesses for a cross-type ordinary edge in the
# 2+2 repeated-disjoint-slack family, not just witnesses with six B columns.
# Ordinary rows 0,1 have L=P; rows 2,3 have L=Q; P x Q is in H.
V = range(24)
B = tuple(range(5,12))
P, Q = (12,13), (14,15)
e = (0,2)
E = set(combinations(V,2))
base = {(i,j) for i in range(5) for j in B if (i,j) != (4,5)}
base |= {(i,j) for i in range(4) for j in (P if i < 2 else Q)}
base |= set(product(P,Q))
keep = set(combinations(range(4),2)) | {(4,5)}
full = (1<<24)-1
def mask(xs):
    return sum(1<<i for i in xs)
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def adj(edges):
    a = [0]*24
    for i,j in edges:
        a[i] |= 1<<j
        a[j] |= 1<<i
    return a
def haspm(a):
    @cache
    def p(s):
        if not s:
            return True
        i = (s & -s).bit_length()-1
        t = s ^ (1<<i)
        return any(p(t ^ (1<<j)) for j in bits(t & a[i]))
    return p

def cut_obstruction(h, fixed):
    # X=F+C has 13 vertices, F odd, C even, all F x C in H.
    # A guaranteed 6-matching in X requires a 5-matching in Y=V-X.
    # If t in C is guaranteed G-complete to Y, then Y+t matches but
    # X-t cannot. Test every such biclique, not only a guessed split.
    pf = haspm(fixed)
    seen = set()
    for n in h:
        for fsize in (5,7,9):
            if n.bit_count() < fsize:
                continue
            for fs in combinations(bits(n),fsize):
                F = mask(fs)
                if F in seen:
                    continue
                seen.add(F)
                common = full
                for i in fs:
                    common &= h[i]
                if common.bit_count() < 13-fsize:
                    continue
                if not any(pf(F ^ (1<<i)) for i in fs):
                    continue
                for cs in combinations(bits(common),13-fsize):
                    C = mask(cs)
                    Y = full ^ (F|C)
                    if any(Y & ~fixed[i] == 0 for i in cs) and pf(C):
                        return (fs,cs)
    return None

@cache
def parts(n,k,lo=1):
    if k == 0:
        return [()] if n == 0 else []
    return [(v,)+rest for v in range(lo,n+1,2)
            for rest in parts(n-v,k-1,v)]

tot = Counter()
by = Counter()
examples = {}
# In a genuine witness for 0--2, their twins 1,3 are absent by partner
# exchange. In a Tutte partition for G[S]-e let t be the barrier size.
# Since G[S] matches, there are exactly t+2 odd components, with 0,2
# in distinct odd components. Merge any even components into odd ones.
# Nonbarrier vertices in the group of 0 must miss 2: B or Q. In the
# group of 2 they must be B or P. In the t remaining groups: B only.
for t in range(6):
    for a in range(1,13-t,2):            # group size containing 0
        for b in range(1,13-t-a+1,2):    # group size containing 2
            for neutral in parts(12-t-a-b,t):
                sizes = (a,b)+neutral
                for nq,np_ in product(range(min(2,a-1)+1),range(min(2,b-1)+1)):
                    bcounts = (a-1-nq,b-1-np_)+neutral
                    nb = sum(bcounts)
                    if nb > 7:
                        continue
                    # Position of the exceptional B-column y=5; -1 means
                    # it is not in the nonbarrier groups.
                    for yg in range(-1,len(sizes)):
                        if (yg == -1 and nb == 7) or (yg >= 0 and not bcounts[yg]):
                            continue
                        if yg > 2 and neutral[yg-2] == neutral[yg-3]:
                            continue
                        groups = [[0,*Q[:nq]],[2,*P[:np_]]] + [[] for _ in neutral]
                        col = 6
                        for z,num in enumerate(bcounts):
                            if z == yg:
                                groups[z].append(5)
                                num -= 1
                            groups[z].extend(range(col,col+num))
                            col += num
                        H = base.copy()
                        for g1,g2 in combinations(groups,2):
                            for i,j in product(g1,g2):
                                ij = tuple(sorted((i,j)))
                                if ij != e:
                                    H.add(ij)
                        tot["group templates"] += 1
                        h = adj(H)
                        if H & keep or max(n.bit_count() for n in h)>9:
                            continue
                        tot["capacity legal"] += 1
                        g = [full ^ n ^ (1<<i) for i,n in enumerate(h)]
                        pm = haspm(g)
                        if not pm(4095):
                            continue
                        tot["root matches"] += 1
                        nonbar = mask(i for grp in groups for i in grp)
                        # All ways of adding t barrier vertices, retaining
                        # distinctions between y,x and ordinary columns.
                        pools = [[i for i in vs if not (nonbar >> i & 1)]
                                 for vs in ((4,),(5,),B[1:],P,Q,range(16,24))]
                        def barriers(j,left,added):
                            if not left:
                                yield added
                            elif j<len(pools):
                                for k in range(min(left,len(pools[j]))+1):
                                    yield from barriers(j+1,left-k,added | mask(pools[j][:k]))
                        eligible = []
                        for bar in barriers(0,t,0):
                            s = nonbar | bar
                            if pm(s) and pm(full ^ s):
                                eligible.append(s)
                        if not eligible:
                            continue
                        tot["positive template"] += 1
                        tot["positive half types"] += len(eligible)
                        sat = {i for i,n in enumerate(h) if n.bit_count()==9}
                        fix = adj(keep | {ij for ij in E-H if set(ij)&sat})
                        obs = cut_obstruction(h,fix)
                        key = (t,sizes,nb,nq,np_,bool(obs))
                        by[key] += len(eligible)
                        if not obs:
                            tot["unexcluded template"] += 1
                            examples.setdefault((t,sizes), (groups,hex(eligible[0]),
                                                           sorted(H-base)))
                        pm.cache_clear()

print("Repeated disjoint slack 2+2: exhaustive cross-edge witness census")
print(sorted(tot.items()))
print("(barrier,group sizes,nonbarrier columns,#Q in first,#P in second,13-cut exclusion): half types")
for k,v in sorted(by.items()):
    print(k,v)
print("First surviving template per barrier shape (if any):")
for k,v in sorted(examples.items()):
    print(k,v)
```
