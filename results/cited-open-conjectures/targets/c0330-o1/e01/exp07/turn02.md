```python
from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import comb

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

# Exact path/center test, including cliques using a newly added core edge.
def certify(banks, components, s):
    G, groups, cells = [], [], []
    def add(x,y):
        G[x] |= 1<<y
        G[y] |= 1<<x
    for bank in banks:
        cell = []
        previous = len(G)
        for size in bank:
            a = len(G)
            G.extend([0]*size)
            g = ((1<<size)-1)<<a
            cell.append(g)
            groups.append(g)
            for x in range(a,a+size):
                for y in range(previous):
                    add(x,y)
                for y in range(a,x):
                    add(x,y)
        cells.append(cell)
    t = len(G)
    for shape,colors in components:
        a = len(G)
        for i,col in enumerate(colors):
            x = len(G)
            G.append(0)
            for j in bits(col):
                for v in bits(groups[j]):
                    add(x,v)
            for j in range(i):
                if shape[i] >> j & 1:
                    add(x,a+j)
    n = len(G)
    e = sum(a.bit_count() for a in G)//2
    m = n-s
    assert e < comb(s,2)+s*m+(m+3)//2 and m>=5 and m%2
    core = (1<<t)-1
    @lru_cache(maxsize=16384)
    def L(U):
        return sum(max((g & U).bit_count() for g in cell) for cell in cells)

    def has(A,x=-1,y=-1):
        extra = (1<<x | 1<<y) if 0<=x<y<t else 0
        cl = [(0,core)]
        for z in range(t,n):
            cl += [(p | 1<<z, D & A[z]) for p,D in cl if p & ~A[z] == 0]
        @lru_cache(maxsize=8192)
        def enough(U):
            for Z,D in cl:
                if Z & ~U:
                    continue
                V = U & D
                need = s-Z.bit_count()
                if L(V)>=need:
                    return True
                if extra and V & extra == extra and 2+L(V & G[x] & G[y])>=need:
                    return True
            return False
        for b in range(n):
            for c in bits(A[b] & ~((1<<(b+1))-1)):
                mid = A[b] & A[c]
                if mid.bit_count()<s:
                    continue
                for a in bits(A[b] ^ (1<<c)):
                    three = mid & A[a]
                    if three.bit_count()<s:
                        continue
                    for d in bits(A[c] & ~((1<<a)|(1<<b))):
                        U = three & A[d]
                        if U.bit_count()>=s and enough(U):
                            return True
        return False

    if has(G):
        return "already_contains"
    for x,y in combinations(range(n),2):
        if G[x]>>y & 1:
            continue
        A = G.copy()
        A[x] |= 1<<y
        A[y] |= 1<<x
        if not has(A,x,y):
            return "free_not_saturated"
    print("CANDIDATE", dict(banks=banks, components=components, s=s,n=n,m=m,e=e,
                            bound=comb(s,2)+s*m+(m+3)//2, adjacency=G),flush=True)
    return "SATURATED"

shapes = [(0,), (2,1), (2,5,2), (6,5,3)]
def run(banks,st):
    st["cores"]+=1
    sizes = sum(banks,())
    t = sum(sizes)
    full = (1<<len(sizes))-1
    bankmasks = []
    pos = 0
    for bank in banks:
        bankmasks.append(((1<<len(bank))-1)<<pos)
        pos+=len(bank)
    L = [sum(max((sizes[i] for i in bits(mask & B)),default=0) for B in bankmasks)
         for mask in range(full+1)]
    deg = [sum(sizes[i] for i in bits(mask)) for mask in range(full+1)]
    q = sum(a*b for bank in banks for a,b in combinations(bank,2))
    paired = [B for B in bankmasks if B.bit_count()==2]
    allhits = (1<<len(paired))-1
    for s in range(4,L[full]+1):
        h = t-s
        D = 2*q+3-h*(h-2)
        if D<=0 or any(L[full^B]+3<s for B in paired):
            continue
        st["core_s"]+=1
        base = sum(1<<j for j,B in enumerate(paired) if L[full^B]>=s)
        lib = []
        for shape in shapes:
            z = len(shape)
            zall = (1<<z)-1
            eshape = sum(v.bit_count() for v in shape)//2
            cliques = [p for p in range(1<<z)
                       if all((p ^ (1<<i)) & ~shape[i] == 0 for i in bits(p))]
            good = []
            for nbr in shape:
                d = nbr.bit_count()
                # Two or more fringe components force L(color)>=s.
                # A vertex of degree s forces its K_s neighborhood universal,
                # hence cannot improve on the conjectured bound.
                good.append([c for c in range(full+1)
                             if L[c]>=s and deg[c]+d>=s+1
                             and all(L[c & ~B]+d>=s for B in bankmasks if B & ~c)])
            for colors in product(*good):
                if z==2 and colors[0]>colors[1]:
                    continue
                if z==3 and (colors[0]>colors[2] or
                        (eshape==3 and not colors[0]<=colors[1]<=colors[2])):
                    continue
                cost = 2*(sum(deg[c]-s for c in colors)+eshape)-z
                assert cost>=0
                if cost>=D:
                    continue
                Dp = {}
                for p in cliques:
                    u = full
                    for i in bits(p):
                        u &= colors[i]
                    Dp[p] = u
                def enough(U,F):
                    return any(p & ~F == 0 and p.bit_count()+L[U & V]>=s
                               for p,V in Dp.items())
                incidence = [sum(1<<i for i in range(z) if colors[i]>>j & 1)
                             for j in range(len(sizes))]
                if any(not enough(colors[i] & ~B, shape[i] & incidence[j])
                       for i in range(z) for B in bankmasks for j in bits(B & ~colors[i])):
                    continue
                if any(not enough(colors[i]&colors[j],shape[i]&shape[j])
                       for i,j in combinations(range(z),2) if not shape[i]>>j&1):
                    continue
                hit = base
                for j,B in enumerate(paired):
                    u,v = bits(B)
                    if enough(full^B,incidence[u]&incidence[v]):
                        hit |= 1<<j
                lib.append((cost,shape,colors,hit))
        lib.sort()
        st["admissible_component_types"]+=len(lib)
        # Sorted multisets of two or three components; at most 8 fringe vertices.
        @lru_cache(maxsize=None)
        def compatible(cs,ds):
            return all(L[c&d]>=s for c in cs for d in ds)
        def rec(start,seq,cost,f,hit):
            if len(seq)>=2 and h+f>=5 and (h+f)%2:
                st["below_and_fringe_local"]+=1
                if hit==allhits:
                    st["all_common_cliques"]+=1
                    comps=[(lib[j][1],lib[j][2]) for j in seq]
                    st[certify(banks,comps,s)]+=1
            if len(seq)==3:
                return
            for j in range(start,len(lib)):
                dc,shape,colors,hh=lib[j]
                if cost+dc>=D:
                    break
                if f+len(shape)<=8 and all(compatible(lib[i][2],colors) for i in seq):
                    rec(j,seq+(j,),cost+dc,f+len(shape),hit|hh)
        rec(0,(),0,0,base)

pairs = [(a,b) for a in range(1,5) for b in range(1,a+1)]
for anchor in [0,1,2,3]:
    st=Counter()
    for A,B in combinations_with_replacement(pairs,2):
        run((A,B)+(((anchor,),) if anchor else ()),st)
    print("anchor",anchor,dict(st),flush=True)
```
