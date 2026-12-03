```python
from itertools import permutations, product, combinations
from collections import Counter
from functools import reduce
from operator import xor
from time import monotonic
from pysat.solvers import Cadical195

# Test whether the one-shell repairs can coexist as actual centers.
# In an identity-allocation box there are THREE forced parallel matchings,
# not one: its four output blocks are cosets of the same affine plane.
text = "0416352672351662270243713417052762136547025320314731203602433113652762"
P = list(permutations(range(8)))
G = [p for p in P if all((x>>2)==(p[0]>>2) for x in p[:4])
     and sum(x>y for i,x in enumerate(p) for y in p[i+1:])%2==0]
tags = {}
r = 0
for p in P:
    if p not in tags:
        for g in G:
            tags[tuple(g[a] for a in p)] = int(text[r])
        r += 1
assert r == 70
states = list(product(range(6), repeat=4))
start = monotonic()

def run(d, exact_axes, pin, translations, budget):
    slots = [(i,i^d) for i in range(8) if i<(i^d)]
    directions = (1,2*d,2*d+1)
    opts, moves, acts = [], [], []
    for i,j in slots:
        labels = sorted((2*i,2*i+1,2*j,2*j+1))
        O = []
        for a in directions:
            edges = tuple((x,x^a) for x in labels if x<(x^a))
            O.extend((edges,edges[::-1]))
        opts.append(O)
        def read(v):
            A,B = v
            return (O.index((tuple(sorted(A)),tuple(sorted(B)))),
                    (i if A[0]>A[1] else 0) ^ (j if B[0]>B[1] else 0))
        M, H = [], []
        for A,B in O:
            L = []
            for a,b in product(range(2),repeat=2):
                v = [list(A),list(B)]
                v[0][a],v[1][b] = v[1][b],v[0][a]
                L.append(read(v))
            assert len({k for k,s in L})==4
            M.append(L)
            H.append([read(([x^t for x in A],[x^t for x in B]))
                      for t in ((0,)+directions if translations else (0,))])
        moves.append(M)
        acts.append(H)

    shape = {w:tuple(a//2 for a in w) for w in states}
    count = {w:tuple(shape[w].count(a) for a in range(3)) for w in states}
    forced = [w for w in states if 4 in count[w]]
    one = {w for w in states if any(count[w][a]==3 for a in exact_axes)}
    # Other optional words can be deleted from any feasible packing if
    # they do not supply a required row. Three-of-a-kind cannot be active.
    cand = {w for w in states if w in forced or
            (3 not in count[w] and any(count[w][a]==2 for a in exact_axes))}
    ids = {}
    nv = 0
    for w in sorted(cand):
        for c in range(8):
            if (w,c) in ids: continue
            nv += 1
            for t in range(4 if translations else 1):
                I = [acts[b][w[b]][t] for b in range(4)]
                wc = (tuple(k for k,s in I), c^reduce(xor,(s for k,s in I)))
                assert wc not in ids or ids[wc]==nv
                ids[wc]=nv
    V = {w:[ids[w,c] for c in range(8)] for w in cand}
    nbr = {w:[(w[:b]+(k,)+w[b+1:],s) for b in range(4)
              for k,s in moves[b][w[b]]] for w in states}
    # Each first-shell axis requires 192 selected two-defect words:
    # (128*8-128*2)/4. There are 24 disjoint 16-word components, each
    # K_{2,2} square K_{2,2}. Adjacent actives collide. Equality at 8
    # per component forces a whole bipartition side by connectedness.
    phase = {}
    with Cadical195() as S:
        for w in sorted(cand):
            for a in exact_axes:
                if count[w][a]!=2: continue
                comp = (a,tuple((b,k) for b,k in enumerate(w) if k//2==a))
                if comp not in phase:
                    nv += 1
                    phase[comp]=nv
                other = [k for k in shape[w] if k!=a]
                f = phase[comp]*(1 if other[0]==other[1] else -1)
                S.add_clause([-f]+V[w])
                for v in V[w]: S.add_clause([-v,f])
        assert len(phase)==24*len(exact_axes)
        for w in forced:
            S.add_clause(V[w])
            if pin and count[w][0]==4:
                p=[None]*8
                for b,(i,j) in enumerate(slots):
                    A,B=opts[b][w[b]]
                    p[i],p[j]=A[0]//2,B[0]//2
                S.add_clause([V[w][tags[tuple(p)]]])
        if not pin:
            S.add_clause([V[(0,)*4][0]])
        # At most one hit at EVERY odd syndrome in the box, including
        # the two- and three-defect rows omitted in the previous test.
        pairs, covered, dead = set(),set(),set()
        for w in states:
            for c in range(8):
                xs = V.get(w,[])+[V[u][c^s] for u,s in nbr[w] if u in V]
                D = set(xs)
                if len(D)!=len(xs):
                    dead.update(k for k,n in Counter(xs).items() if n>1)
                D=tuple(sorted(D))
                pairs.update(combinations(D,2))
                if w in one: covered.add(D)
        for k in sorted(dead): S.add_clause([-k])
        for a,b in sorted(pairs): S.add_clause([-a,-b])
        for D in sorted(covered): S.add_clause(list(D))
        S.conf_budget(budget)
        status=S.solve_limited()
        print("d, required axes, fixed first-axis tags, translation quotient:",
              d,exact_axes,pin,translations,"result:",status,
              "conflicts:",S.accum_stats()['conflicts'],flush=True)
        if status is not True: return status
        m=set(S.get_model())
        chosen={w:c for w in V for c in range(8) if V[w][c] in m}
        assert len(chosen)==sum(k in m for vs in V.values() for k in vs)
        # Independent check on actual even permutations (not SAT clauses).
        # Any odd permutation outside this box has at most one transposition
        # taking it into the box: the two misplaced labels must be exchanged.
        T=[(a,b) for i,j in slots for a,b in
           combinations(sorted((2*i,2*i+1,2*j,2*j+1)),2)]
        hits=set()
        required_hits=0
        for w,c in chosen.items():
            p=[0]*16
            for b,(i,j) in enumerate(slots):
                A,B=opts[b][w[b]]
                p[2*i:2*i+2]=A
                p[2*j:2*j+2]=B
            par=sum(x>y for i,x in enumerate(p) for y in p[i+1:])%2
            for mask in range(256):
                flips=[i for i in range(8) if mask>>i&1]
                if len(flips)%2!=par or reduce(xor,flips,0)!=c: continue
                q=bytearray(p)
                for i in flips: q[2*i],q[2*i+1]=q[2*i+1],q[2*i]
                for a,b in T:
                    q[a],q[b]=q[b],q[a]
                    key=bytes(q)
                    assert key not in hits
                    hits.add(key)
                    q[a],q[b]=q[b],q[a]
        for q in hits:
            pat=[q[2*i]^q[2*i+1] for i,j in slots]
            if any(pat.count(directions[a])==3 for a in exact_axes):
                required_hits+=1
        assert required_hits==len(one)*128 and len(hits)==len(chosen)*16*24
        print("verified active words, even centers, distinct in-box odd hits, required shell hits:",
              len(chosen),len(chosen)*16,len(hits),required_hits,flush=True)
        return True

# A failure with prescribed tags need not be a failure for other tags.
# Drop pins and then quotient symmetry if a contradiction is obtained.
for d in (1,5,2,3,4,6,7):
    if monotonic()-start>190: break
    s=run(d,(0,),True,True,20000)
    if s is False:
        s=run(d,(0,),False,True,40000)
        if s is False:
            run(d,(0,),False,False,50000)
            break
    elif s is True and d==1:
        s3=run(d,(0,1,2),True,True,30000)
        if s3 is False:
            run(d,(0,1,2),False,True,30000)
```
