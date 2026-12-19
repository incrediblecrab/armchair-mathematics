```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement
import networkx as nx

# High rows are 0..6, high columns 0..7, separately numbered.
# The unique degree-six copy in I+A is a high row.
def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

# Four low-low edges must have matching number >=3: a cover of size
# <=2 would separate the remaining low-row vertices from low-column vertices.
def low_shapes():
    from itertools import combinations
    out = {}
    for ee in combinations(range(16), 4):
        E = [(v//4, v%4) for v in ee]
        if not any(len({x for x,y in T}) == len({y for x,y in T}) == 3
                   for T in combinations(E, 3)):
            continue
        dr = sorted(Counter(x for x,y in E).values(), reverse=True)
        dc = sorted(Counter(y for x,y in E).values(), reverse=True)
        key = (tuple(dr), tuple(dc))
        out.setdefault(key, E)
    assert len(out) == 4
    return list(sorted(out.items()))

def low_profiles(E):
    nr = [sum(1 << y for x,y in E if x == t) for t in range(8)]
    nc = [sum(1 << x for x,y in E if y == t) for t in range(7)]
    def subsets(nb):
        ret = []
        for mask in range(1 << len(nb)):
            N = 0
            for t in bits(mask):
                N |= nb[t]
            ds = tuple(sorted((4 - nb[t].bit_count() for t in bits(mask)), reverse=True))
            ds0 = tuple(sorted((4 - nb[t].bit_count() for t in range(len(nb))
                                if not (mask >> t & 1)), reverse=True))
            ret.append((mask.bit_count(), N, ds, ds0))
        return ret
    rows, cols = subsets(nr), subsets(nc)
    P = defaultdict(set)
    for i,NI,di,oi in rows:
        for J,(j,NJ,dj,oj) in enumerate(cols):
            if NI & J:
                continue
            # At most two matched vertices are outside the rectangle.
            for u in range(3):
                a, b = 7-j-u, 8-i-(2-u)
                if min(a,b) < 1:
                    continue
                ri, cj = 8-b+NI.bit_count(), 7-a+NJ.bit_count()
                if i and ri < i+3 or j and cj < j+3:
                    continue
                if i and j:
                    if ri != i+3 or cj != j+3:
                        continue
                    if NI.bit_count()+NJ.bit_count() != 4:
                        continue
                P[a,b,i,j].add((dj,oj,di,oi))
    return P

def canon(G, colors):
    def rooted(x,p):
        return (colors[x], tuple(sorted(rooted(v,x) for v in G[x] if v != p)))
    return min(rooted(x,-1) for x in nx.center(G))

def components():
    seen, ans = set(), [[],[]]
    for v in range(1,12):
        graphs = [nx.empty_graph(1)] if v == 1 else nx.nonisomorphic_trees(v)
        for G in graphs:
            color = nx.bipartite.color(G)
            for side in (0,1):
                X = [x for x in G if color[x] == side]
                Y = [y for y in G if color[y] != side]
                if len(X)>7 or len(Y)>8:
                    continue
                E = [(i,j) for i,x in enumerate(X) for j,y in enumerate(Y) if y in G[x]]
                for mark in [None]+X:
                    m = int(mark is not None)
                    if any(G.degree(x) >= 5+int(x==mark) for x in G):
                        continue
                    # A degree-five heavy leaf wastes >=2 zeros. With waste
                    # <=1, at most one high column lies outside W, so no low
                    # companion fits (its low-low degree is <=2). With waste
                    # one, both companions must be identical degree-five high
                    # rows. Their shared heavy entry cannot be critical;
                    # if neither has one, two isolates already exceed slack 17.
                    # For a degree-six leaf, waste zero likewise forces two
                    # high isolates, since all five outside columns are low.
                    base = {x:(10-int(x==mark) if G.degree(x)==0 else
                               2-int(x==mark) if G.degree(x)==1 else 0)
                            for x in G}
                    excess = 11-v-m-sum(base.values())
                    if excess < 0:
                        continue
                    key = canon(G, {x:2 if x==mark else int(x in X) for x in G})
                    if key in seen:
                        continue
                    seen.add(key)
                    intervals = []
                    for i,j in E:
                        # Sum endpoint zero budgets on the row side of G-e.
                        # Each internal edge consumes 11 zeros. What is left
                        # after waste is exactly |W_e|-1.
                        sideX = {X[i]}
                        stack = [X[i]]
                        while stack:
                            x = stack.pop()
                            for z in G[x]:
                                if z not in sideX and not (x==X[i] and z==Y[j]):
                                    sideX.add(z)
                                    stack.append(z)
                        lo = 1+len(sideX)+int(mark in sideX)+sum(base[x] for x in sideX)
                        intervals.append((lo,lo+excess))
                    ans[m].append((len(X),len(Y),E,intervals,
                                   X.index(mark) if m else -1))
    return ans

@lru_cache(None)
def fit(D, O, J, K):
    # Exact feasibility of one mixed block with the D x J rectangle zero.
    # Max-flow cut inequalities for all high subsets reduce to the largest
    # a degrees in D and b in O, since capacities depend only on a,b.
    if D and D[0]>len(K) or J and J[0]>len(O):
        return False
    if sum(D)+sum(O) != sum(J)+sum(K):
        return False
    for a in range(len(D)+1):
        for b in range(len(O)+1):
            if (sum(D[:a])+sum(O[:b]) >
                sum(min(b,z) for z in J)+sum(min(a+b,z) for z in K)):
                return False
    return True

def split_degrees(degs):
    def key(M):
        return tuple(sorted((degs[t] for t in bits(M)),reverse=True))
    full = (1<<len(degs))-1
    return [(key(M),key(full^M)) for M in range(full+1)]

def make_forest(comps):
    E, interval = [], []
    r=s=0
    mark=-1
    for a,b,ee,ii,m in comps:
        if m>=0:
            mark=r+m
        E.extend((r+x,s+y) for x,y in ee)
        interval.extend(ii)
        r+=a
        s+=b
    assert (r,s,len(E))==(7,8,12) and mark>=0
    H = [0]*7
    HT = [0]*8
    for x,y in E:
        H[x] |= 1<<y
        HT[y] |= 1<<x
    dr = [5+int(x==mark)-h.bit_count() for x,h in enumerate(H)]
    dc = [5-h.bit_count() for h in HT]
    return E, interval, H, HT, dr, dc, mark

def unions(H):
    n = [0]*(1<<len(H))
    for z in range(1,len(n)):
        t = z & -z
        n[z] = n[z^t] | H[t.bit_length()-1]
    return n

def options(F, profiles):
    E,interval,H,HT,dr,dc,mark = F
    rn,cn = unions(H),unions(HT)
    sr,sc = split_degrees(dr),split_degrees(dc)
    all_opts = []
    for (x,y),(lo,hi) in zip(E,interval):
        opts = []
        xf,yf = 1<<x,1<<y
        for A in range(1,128):
            if A & HT[y] != xf:
                continue
            a = A.bit_count()
            free = 255^rn[A]
            sub = free
            while True:
                B = sub|yf
                b = B.bit_count()
                for u in (0,1,2):
                    j,i = 7-a-u,8-b-(2-u)
                    if min(i,j)<0 or not lo<=a+i<=hi:
                        continue
                    # If a whole shore is high, its opposite shore contains
                    # every non-neighbor, plus the endpoint of the target.
                    if i==0 and sub!=free or j==0 and A!=((127^cn[B])|xf):
                        continue
                    for dj,oj,di,oi in profiles.get((a,b,i,j),()):
                        if fit(*sr[A],dj,oj) and fit(*sc[B],di,oi):
                            opts.append((A,B,i,j))
                            break
                if not sub:
                    break
                sub = (sub-1)&free
        if not opts:
            return []
        all_opts.append(opts)
    return all_opts

def pack(F,opts):
    E,_,_,_,dr,dc,_ = F
    ar,bc,il,jl = [0]*8,[0]*7,[0]*8,[0]*7
    def dfs(rest):
        if not rest:
            return True
        best=None
        for e in rest:
            x,y = E[e]
            ok=[o for o in opts[e] if not(o[0]&ar[y] or o[1]&bc[x])
                and o[2]+il[y]<=8-dc[y] and o[3]+jl[x]<=7-dr[x]]
            if not ok:
                return False
            if best is None or len(ok)<len(best):
                best,which=ok,e
        x,y=E[which]
        for A,B,i,j in best:
            ar[y]^=A; bc[x]^=B; il[y]+=i; jl[x]+=j
            if dfs(rest-{which}):
                return True
            ar[y]^=A; bc[x]^=B; il[y]-=i; jl[x]-=j
        return False
    return dfs(set(range(12)))

shapes = low_shapes()
profiles = [low_profiles(E) for key,E in shapes]
plain, marked = components()
forests = [make_forest((T,U,V)) for T in marked
           for U,V in combinations_with_replacement(plain,2)
           if T[0]+U[0]+V[0]==7 and T[1]+U[1]+V[1]==8]
print("Marked forest types after component waste bounds:",len(forests),flush=True)
survivors = []
for t,((key,LL),P) in enumerate(zip(shapes,profiles)):
    individual = packed = 0
    for f,F in enumerate(forests):
        opts = options(F,P)
        if opts:
            individual += 1
            if pack(F,opts):
                packed += 1
                survivors.append((t,f))
    print("LL",key,"representative",LL,"individual",individual,
          "joint high-mask/low-capacity relaxation",packed,flush=True)
print("Surviving (LL type, forest index):",len(survivors),survivors[:50])
```
