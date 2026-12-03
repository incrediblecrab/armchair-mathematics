```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from math import comb

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

shapes = [(0,), (2,1), (2,5,2), (6,5,3)]
def graph(banks, components):
    G, cells, legs = [], [], []
    for bank in banks:
        old = len(G)
        cell = []
        for a in bank:
            i = len(G)
            g = ((1<<a)-1)<<i
            cell.append(g)
            legs.append(g)
            for x in range(i,i+a):
                G.append((g ^ (1<<x)) | ((1<<old)-1))
            for x in range(old):
                G[x] |= g
        cells.append(cell)
    t = len(G)
    for j,cs in components:
        o = len(G)
        for i,c in enumerate(cs):
            U = sum(legs[b] for b in bits(c))
            G.append(U | (shapes[j][i]<<o))
            for x in bits(U):
                G[x] |= 1<<(o+i)
    return G,cells,t

def center(G,cells,t,x=-1,y=-1,stop=None):
    A = G.copy()
    if x>=0:
        A[x] |= 1<<y
        A[y] |= 1<<x
    xy = ((1<<x)|(1<<y)) if 0<=x<y<t else 0
    cl = [(0,(1<<t)-1)]
    for v in range(t,len(A)):
        cl += [(Z|1<<v,D&A[v]) for Z,D in cl if not Z&~A[v]]
    @lru_cache(None)
    def L(U):
        return sum(max((U&g).bit_count() for g in cell) for cell in cells)
    best = -1
    seen = set()
    for b in range(len(A)):
        for c in bits(A[b] & ~((1<<(b+1))-1)):
            M = A[b]&A[c]
            if M.bit_count() <= best: continue
            for a in bits(A[b] ^ (1<<c)):
                T = M&A[a]
                if T.bit_count() <= best: continue
                for d in bits(A[c] & ~((1<<b)|(1<<a))):
                    U = T&A[d]
                    if U in seen or U.bit_count()<=best: continue
                    seen.add(U)
                    for Z,D in cl:
                        if Z&~U: continue
                        V = D&U
                        w = L(V)
                        if xy and V&xy==xy:
                            w = max(w,2+L(V&G[x]&G[y]))
                        best = max(best,w+Z.bit_count())
                        if stop is not None and best>=stop:
                            return best
    return best

# Report an exact profile even if the unlimited-multiplicity search is empty.
G,cc,t = graph([(4,),(2,2,1)],[])
print("control K4 join (2K2 + K1)", "edges",sum(g.bit_count() for g in G)//2,
      "before",center(G,cc,t),"after",dict(Counter(center(G,cc,t,x,y)
      for x,y in combinations(range(len(G)),2) if not G[x]>>y&1)),flush=True)

# Exhaust all diagonal paired banks (ai,bi), ai>=bi>=1, with zero or one
# uniformly colored clique anchor, and at least two colored fringe components.
# Vertices in a fringe component may have different colors. Require no
# universal vertex. Neither the order nor the number of banks is input-bounded.
#
# W = maximum core clique, d = W-s >= 0, B = sum bi, h = d+B.
# The strict edge budget is C < D = 2 sum ai*bi + 3 - h*(h-2), where
# C = sum_components [2 sum_v(deg_core(v)-s) + 2e(component)-|component|].
# Each fringe vertex sees a core s-clique by a nonedge to a different
# component. A critical bank i needs ri=ai-d>0 common fringe clique vertices
# in ONE component, each seeing both legs. Thus ri<=3. Charge bi for ri=1,
# 2*ri*bi for ri>=2. Charges add: degree_core-L(color) includes every doubled
# bank's bi. Only an isolate has negative shape offset (-1); it can only hit
# ri=1, and its cost covers the charges since its core excess is >=1.
# Consequently 0 < D-charge <= 4-(d-1)^2+3B-B^2, so B<=3 and d<=3.
# With no universal vertex the uniform anchor is omitted somewhere, hence
# its order is <=d. An isolate of total degree s would force its s-clique
# neighborhood universal. So its cost is positive too.

def core_search(pairs,anchor,d,st):
    banks = pairs + (((anchor,),) if anchor else ())
    B = sum(b for a,b in pairs)
    s = sum(a for a,b in pairs)+anchor-d
    if s<4: return
    h = d+B
    D = 2*sum(a*b for a,b in pairs)+3-h*(h-2)
    need = [max(0,a-d) for a,b in pairs]
    charge = [b*(1 if r==1 else 2*r) for (a,b),r in zip(pairs,need)]
    if sum(charge)>=D: return
    st["core_parameters"]+=1
    legs=sum(banks,())
    full=(1<<len(legs))-1
    amask=(1<<(len(legs)-1)) if anchor else 0
    abits=[3<<(2*i) for i in range(len(pairs))]
    masks=abits+([amask] if anchor else [])
    L=[sum(max((legs[j] for j in bits(c&M)),default=0) for M in masks)
       for c in range(full+1)]
    deg=[sum(legs[j] for j in bits(c)) for c in range(full+1)]
    target=sum((1<<i) for i,r in enumerate(need) if r)
    if anchor: target|=1<<len(pairs)
    lib=[]
    for j,S in enumerate(shapes):
        z=len(S)
        offset=sum(v.bit_count() for v in S)-z
        cls=[p for p in range(1<<z) if all((p^(1<<i))&~S[i]==0 for i in bits(p))]
        good=[]
        for N in S:
            f=N.bit_count()
            good.append([c for c in range(full+1) if L[c]>=s and deg[c]+f>s
                         and 2*(deg[c]-s)+offset<D
                         and all(L[c&~M]+f>=s for M in masks if M&~c)])
        for cs in product(*good):
            if (j==1 and cs[0]>cs[1]) or (j==2 and cs[0]>cs[2]) or (
                    j==3 and cs!=tuple(sorted(cs))): continue
            cost=2*sum(deg[c]-s for c in cs)+offset
            if cost>=D: continue
            ZD=[]
            for Z in cls:
                u=full
                for i in bits(Z): u &= cs[i]
                ZD.append((Z,u))
            def common(U,F):
                return any(not Z&~F and Z.bit_count()+L[U&u]>=s for Z,u in ZD)
            inc=[sum(1<<i for i in range(z) if cs[i]>>v&1) for v in range(len(legs))]
            if any(not common(cs[i]&~M,S[i]&inc[v]) for i in range(z)
                   for M in masks for v in bits(M&~cs[i])): continue
            if j==2 and not common(cs[0]&cs[2],S[0]&S[2]): continue
            hit=0
            for i,M in enumerate(abits):
                if need[i] and common(full^M,inc[2*i]&inc[2*i+1]):
                    hit|=1<<i
            if anchor and any(not c&amask for c in cs):
                hit|=1<<len(pairs)
            paid=sum(a for i,a in enumerate(charge) if hit>>i&1)
            assert cost>=paid
            if cost+sum(charge)-paid<D:
                lib.append((cost,hit,j,cs))
    lib.sort(key=lambda T:(-T[1].bit_count(),T[0],T[2],T[3]))
    l=len(lib)
    # Minimum further cost to cover a mask, ignoring compatibility.
    size=1<<len(masks)
    suf=[[0]+[D]*(size-1) for _ in range(l+1)]
    for i in reversed(range(l)):
        c,H,_,_=lib[i]
        p=suf[i+1]
        suf[i]=[min(p[v],c+p[v&~H]) for v in range(size)]
    if suf[0][target]>=D: return
    st["cost_cover_feasible"]+=1
    @lru_cache(None)
    def compat(i,j):
        return all(L[c&e]>=s for c in lib[i][3] for e in lib[j][3])
    def rec(start,left,missing,seq,f):
        if suf[start][missing]>=left: return
        if not missing and len(seq)>=2 and h+f>=5 and (h+f)%2:
            comps=[lib[i][2:] for i in seq]
            G,cells,t=graph(banks,comps)
            n=len(G); m=n-s; e=sum(N.bit_count() for N in G)//2
            bound=comb(s,2)+s*m+(m+3)//2
            assert 2*(bound-e)==left and all(N.bit_count()<n-1 for N in G)
            st["all_local_tests"]+=1
            if center(G,cells,t,stop=s)>=s:
                st["already_contains"]+=1
            else:
                for x,y in combinations(range(n),2):
                    if G[x]>>y&1: continue
                    if center(G,cells,t,x,y,s)<s:
                        st["free_not_saturated"]+=1
                        break
                else:
                    st["SATURATED"]+=1
                    print("CANDIDATE",dict(banks=banks,components=comps,s=s,n=n,
                          e=e,bound=bound,adjacency=G),flush=True)
        for i in range(start,l):
            if suf[i][missing]>=left: break
            c,H,j,cs=lib[i]
            if c+suf[i][missing&~H]>=left: continue
            if any(not compat(k,i) for k in seq): continue
            # A zero-cost component is a P2 with two degree-s core colors.
            # Two compatible zero-cost components must use the SAME s-set
            # on all four endpoints. Keep at most nine identical copies.
            # Any augmented witness uses <=7 fringe vertices (4 path + <=3
            # center); fixing the tested edge costs at most two more copies.
            # Truncation does not change parity or the strict edge margin.
            if c==0 and seq.count(i)>=9: continue
            rec(i,left-c,missing&~H,seq+(i,),f+len(cs))
    rec(0,D,target,(),0)

grand=Counter()
for B in range(1,4):
    for d in range(4):
        st=Counter()
        opts=[(a,b) for a in range(1,d+4) for b in range(1,min(B,a)+1)]
        def gen(rem,start,ps):
            if not rem:
                for anchor in range(d+1):
                    core_search(ps,anchor,d,st)
                return
            for i in range(start,len(opts)):
                a,b=opts[i]
                if b<=rem: gen(rem-b,i,ps+((a,b),))
        gen(B,0,())
        grand.update(st)
        print("B,d",B,d,dict(st),flush=True)
print("TOTAL",dict(grand),flush=True)
```
