```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from time import monotonic
import networkx as nx

def verts(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def neighbor_components(A):
    result = []
    for N in A:
        todo, parts = N, []
        while todo:
            reached = todo & -todo
            while True:
                more = reached
                for v in verts(reached):
                    more |= A[v] & N
                if more == reached:
                    break
                reached = more
            parts.append(reached)
            todo &= ~reached
        result.append(parts)
    return result

@lru_cache(None)
def palettes(b):
    return tuple(m for m in range(16) if m.bit_count()==b)

@lru_cache(None)
def predicate(s,helpers,p,t):
    # Bit i represents the complete late assignment encoded in base four by i.
    idx = tuple(2*j for j in verts(helpers))
    flags = bytearray((4**s+7)//8)
    for i in range(4**s):
        seen = p
        for j in idx:
            seen |= 1 << ((i>>j)&3)
        if seen.bit_count() >= t:
            flags[i//8] |= 1 << (i%8)
    return int.from_bytes(flags,"little")

@lru_cache(None)
def options(s,h,b,t):
    return tuple(dict.fromkeys(predicate(s,h,p,t) for p in palettes(b)))

@lru_cache(maxsize=60000)
def universal(s,rows):
    if not rows:
        return True
    opts = [options(s,*row) for row in rows]
    if any(0 in a for a in opts):
        return False
    opts.sort(key=lambda a:(min(x.bit_count() for x in a),-len(a)))
    states = {opts[0][0]}
    for a in opts[1:]:
        states = {x & y for x in states for y in a}
        if 0 in states:
            return False
    return True

def prep(A):
    n = len(A)
    V = (1<<n)-1
    choices = []
    for S in sorted(range(1<<n),key=int.bit_count,reverse=True):
        pos = {v:i for i,v in enumerate(verts(S))}
        data = []
        for v,N in enumerate(A):
            H,R = N&S,N&(V^S)
            h = sum(1<<pos[w] for w in verts(H))
            clique = int(bool(R))
            for w in verts(R):
                adj = R & A[w]
                if adj:
                    clique = 2
                    if any(adj & A[z] for z in verts(adj)):
                        clique = 3
                        break
            data.append((bool(S>>v&1),h,H.bit_count(),R.bit_count(),clique))
        choices.append((S.bit_count(),data))
    return choices

def coarse(choices,e,t):
    for s,D in choices:
        rows = []
        for (late,slots,h,r,clique),ext,need in zip(D,e,t):
            retained = r+ext
            b = min(3,retained) if late else max(clique,int(retained>0),
                                                   2*int(retained>h+1))
            if b<need:
                if b+h<need:
                    break
                rows.append((slots,b,need))
        else:
            if universal(s,tuple(sorted(rows))):
                return True
    return False

def center_certificate(A,e,t,parts,c):
    # Keep just c in this component, and fix its color to 0. At each late
    # vertex join up to three retained neighbors inside its deleted star.
    # Properly color the auxiliary planar graph. PC is the exact set of
    # colors on the original exterior neighbors of c, hence excludes 0.
    n = len(A)
    s = n-1
    pos = {v:i for i,v in enumerate(v for v in range(n) if v!=c)}
    slots = [sum(1<<pos[w] for w in verts(N) if w!=c) for N in A]
    allbits = (1<<(4**s))-1
    lower = max(int(e[c]>0),2*int(e[c]>A[c].bit_count()+1))
    for k in range(lower,min(3,e[c])+1):
        PC = (1<<(k+1))-2
        base = predicate(s,slots[c],PC,t[c])
        if not base:
            return False
        # N(c) is connected. If e[c]>0, each connected component K of
        # N(c) within U has an edge to an exterior neighbor of c. Thus at
        # least one w in K has an exterior-neighbor color in PC.
        required = (1<<len(parts[c]))-1 if e[c] else 0
        which = {w:1<<j for j,K in enumerate(parts[c]) for w in verts(K)}
        easy = 0
        opts = []
        for v in pos:
            at_c = v in which
            b = min(3,e[v]+int(at_c))
            if b>=t[v]:
                if at_c and e[v]:
                    easy |= which[v]   # allow the contact without testing it
                continue
            alts = []
            for p in palettes(b):
                if at_c and not (p&1):
                    continue
                q = predicate(s,slots[v],p,t[v])
                touch = which[v] if at_c and p&PC else 0
                alts.append((q,touch))
            opts.append(tuple(set(alts)))
        states = {(base,easy)}
        for alts in opts:
            states = {(m&q,got|touch) for m,got in states for q,touch in alts}
            if (0,required) in states:
                # Nonempty remaining palette domains can only add contacts;
                # if e[c]==0, ignore the vacuous contact masks instead.
                return False
        if any(m==0 and got&required==required for m,got in states):
            return False
    return True

def main():
    start = monotonic()
    atlas = nx.graph_atlas_g()
    for n in range(1,7):
        totals,failshapes = Counter(),Counter()
        examples = []
        complete = True
        for G in atlas:
            if len(G)!=n or not nx.is_connected(G) or not nx.check_planarity(G)[0]:
                continue
            if monotonic()-start>235:
                complete = False
                break
            A = tuple(sum(1<<w for w in G[v]) for v in range(n))
            parts = neighbor_components(A)
            choices = prep(A)
            totals["connected_shapes"] += 1
            shape = tuple(sorted(tuple(sorted(edge)) for edge in G.edges))
            for e in product(range(4),repeat=n):
                # e[v]=3 means at least three, never exactly three by assumption.
                if any(N.bit_count()+k<2 for N,k in zip(A,e)):
                    continue
                outside = sum(1<<w for w in range(n) if e[w])
                if n>1 and outside.bit_count()<2:
                    continue
                totals["profiles"] += 1
                impossible = any((not e[v] and len(P)>1) or
                                 (e[v] and any(not (K&outside) for K in P))
                                 for v,P in enumerate(parts))
                if impossible:
                    totals["impossible_by_connected_link"] += 1
                    continue
                t = tuple(min(3,N.bit_count()+k) for N,k in zip(A,e))
                if coarse(choices,e,t):
                    totals["independent_palette_certificate"] += 1
                elif any(center_certificate(A,e,t,parts,c) for c in range(n)):
                    totals["shared_contact_certificate"] += 1
                else:
                    totals["unresolved"] += 1
                    failshapes[shape] += 1
                    if len(examples)<8:
                        examples.append((shape,e))
        print("size",n,"complete",complete,dict(totals),"unresolved shapes",
              failshapes.most_common(12),"examples",examples,
              "elapsed",round(monotonic()-start,1),flush=True)
        if not complete:
            break
main()
```
