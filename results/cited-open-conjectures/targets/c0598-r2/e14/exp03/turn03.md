```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(H,s):
    return tuple(m | (((s>>i)&1)<<len(H)) for i,m in enumerate(H))+(s,)

def connected(H):
    seen = cur = 1
    while cur:
        t = 0
        for i in bits(cur): t |= H[i]
        cur = t & ~seen
        seen |= cur
    return seen == (1<<len(H))-1

def has6(H):
    def extend(i,allow,left):
        v = H[i]&allow
        if left==1: return bool(v)
        nxt = allow & ~H[i] & ~(1<<i)
        return any(extend(j,nxt,left-1) for j in bits(v))
    return any(extend(i,((1<<len(H))-1)^(1<<i),5) for i in range(len(H)))

def two_win(H):
    U = (1<<len(H))-1
    N = [m | (1<<i) for i,m in enumerate(H)]
    M = [list(bits(m)) for m in N]
    a = np.array(N,dtype=np.int32)
    W = a[:,None] | a[None,:]
    while not np.any(W==U):
        f = np.zeros_like(W)
        for i,m in enumerate(N):
            f |= ((W&m)==m).astype(np.int32)<<i
        x = np.stack([np.bitwise_or.reduce(f[J,:],axis=0) for J in M])
        v = W | np.stack([np.bitwise_or.reduce(x[:,J],axis=1) for J in M],axis=1)
        if np.array_equal(v,W): return False
        W = v
    return True

# Two nonadjacent entrances of g with DISJOINT triples X and Y.
# For a in X, p,q outside X+Y, any edge pq distinguished by a gives
# z_Y,g,z_X,a,p,q. Thus every component outside X+Y is a module.
# Represent a component by ONE vertex with its nonempty neighbor set S.
# If a in X, b in Y, ab absent, S distinguishes them => a six-path
# a,z_X,g,z_Y,b,s (or its reversal with X and Y exchanged).
# Hence S is a union of components of the bipartite CROSS-NONEDGE graph.
#
# Deleting all but one representative of equal S, then representatives
# strictly dominated by another S, preserves the implication
# "smaller graph two-cop win => original H two-cop win":
# simulate on the quotient. For a dominated vertex a cop at its
# dominator guards exits until the helper arrives. For a component
# module a cop in that module guards all exits; the helper walks to
# any outside neighbor, which dominates the module.
#
# No two-cop lower bound by order is assumed.
X,Y = 7,56
cross = list(product(range(3),range(3,6)))
inside = [(0,1),(3,4)]
actions = []
for p in permutations(range(3)):
    for q in permutations(range(3,6)):
        for swap in range(2):
            h = p+q
            if swap: h = tuple((i+3)%6 for i in h)
            actions.append(h)

def signature(H):
    return min(tuple(sum(1<<p[j] for j in bits(H[i])) for i in sorted(range(6),key=p.__getitem__))
               for p in actions)

def sweep(H,types):
    # Cops only move among the six terminals, continuously dominating
    # all six. In the quotient an uncaptured robber must then stand
    # still on a representative. Can a sweep visit a neighbor of each?
    N = [m | (1<<i) for i,m in enumerate(H)]
    pairs = [(i,j) for i in range(6) for j in range(i,6) if N[i]|N[j]==63]
    todo = set(pairs)
    while todo:
        comp = [todo.pop()]
        cover = 0
        for a,b in comp:
            cover |= (1<<a)|(1<<b)
            step = {(i,j) for i,j in todo if
                    ((N[a]>>i)&(N[b]>>j)&1) or ((N[a]>>j)&(N[b]>>i)&1)}
            todo -= step
            comp.extend(step)
        if all(s&cover for s in types): return True
    return False

# Include all possibilities with at most one edge in each triple.
# With two or more, a universal terminal a in the triple guards all
# exits from C, a component outside that triple. If C touches a, two
# cops can stack on a and use the complete boundary of C-N(a).
# If C misses a, only two exits remain and the pair strategy applies,
# deployed directly from (z,z) once the robber has selected C.
seen = set()
stat = Counter()
by_j = Counter()
survivors = []
for c in range(512):
    for e in range(4):
        H = [0]*6
        for i,j in [cross[k] for k in bits(c)]+[inside[k] for k in bits(e)]:
            H[i] |= 1<<j
            H[j] |= 1<<i
        H = tuple(H)
        sig = signature(H)
        if sig in seen: continue
        seen.add(sig)
        F = add(add(add(H,X),Y),192)
        if has6(F): continue
        stat["base_P6free"] += 1
        eq = [(a,b) for a,b in cross if not (H[a]>>b)&1]
        types = [s for s in range(1,64)
                 if all((s>>a ^ s>>b)&1==0 for a,b in eq) and not has6(add(F,s))]
        if not types: continue
        by_j[len(types)] += 1
        if sweep(H,types):
            stat["winning_sweep_on_all_types"] += 1
            continue
        stat["needed_antichain_search"] += 1
        room = [6-m.bit_count() for m in H]  # each terminal has at least one entrance
        def rec(Q,FQ,allowed,chosen):
            if chosen and connected(Q):
                stat["connected_reduced_graphs"] += 1
                if not two_win(Q):
                    stat["resistant_reduced_graphs"] += 1
                    survivors.append((H,chosen))
            if len(chosen)==9: return
            for k,s in enumerate(allowed):
                I = list(bits(s))
                if not all(room[i] for i in I): continue
                W = add(FQ,s)
                if has6(W): continue
                for i in I: room[i] -= 1
                rec(add(Q,s),W,[t for t in allowed[k+1:] if t&s not in (s,t)],chosen+(s,))
                for i in I: room[i] += 1
        rec(H,F,types,())
print("disjoint nonadjacent triples: base classes",len(seen),"counts",dict(stat),
      "type counts",sorted(by_j.items()),"survivors",survivors[:30],flush=True)

# If this obstruction rules out all disjoint triples of nonadjacent
# entrances, exhaust the remaining 42-edge tables for Delta(H)=6.
# Every one of the 15 columns occurs, and seven triples use 21 slots.
# The nonsingleton columns thus spend exactly six units sum(|S|-1).
# The private columns are uniquely determined up to vertex permutation.
if not survivors:
    group = list(permutations(range(7)))
    imgs = [tuple(sum(1<<p[i] for i in bits(s)) for s in range(128)) for p in group]
    cat = {():tuple(range(len(group)))}
    final = set()
    for step in range(7):
        nxt = {}
        for cols,stab in cat.items():
            spent = sum(s.bit_count()-1 for s in cols)
            d = [sum((s>>i)&1 for s in cols) for i in range(7)]
            if spent==6:
                ns = [0]*7
                for s in cols:
                    for i in bits(s): ns[i] |= s^(1<<i)
                if min(m.bit_count() for m in ns)>=3: final.add(cols)
                continue
            seen_s = set()
            for s in range(1,128):
                cost = s.bit_count()-1
                if not 1<=cost<=6-spent or s==127 or s in seen_s: continue
                if any(d[i]==3 for i in bits(s)): continue
                seen_s.update(imgs[j][s] for j in stab)
                L = cols+(s,)
                # Canonicalize by column sizes first: only permutations
                # carrying the largest column to the smallest mask of
                # its size can attain the minimum ordered key.
                r = max(x.bit_count() for x in L)
                low = (1<<r)-1
                big = [x for x in L if x.bit_count()==r]
                choices = [j for j,T in enumerate(imgs) if any(T[x]==low for x in big)]
                def order(T):
                    return tuple(sorted((T[x] for x in L),key=lambda x:(-x.bit_count(),x)))
                rep = min(order(imgs[j]) for j in choices)
                if rep not in nxt:
                    nxt[rep] = tuple(j for j,T in enumerate(imgs) if order(T)==rep) if L==rep else tuple(
                        j for j,T in enumerate(imgs)
                        if tuple(sorted((T[x] for x in rep),key=lambda x:(-x.bit_count(),x)))==rep)
        cat = nxt
    print("42-edge Delta=6 surviving incidence tables up to isomorphism",len(final),
          [list(map(lambda x:list(bits(x)),cols)) for cols in sorted(final)])
```
