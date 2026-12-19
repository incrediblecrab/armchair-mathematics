```python
import tempfile
from pathlib import Path
from collections import Counter
import sys, time

work = Path(tempfile.mkdtemp(prefix="forest7x7_"))
source = r'''
from collections import Counter
from functools import lru_cache
import networkx as nx

FULL = 127
P = 7
pc = int.bit_count

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def transpose(F):
    return tuple(sum(1 << i for i in range(7) if F[i] >> j & 1)
                 for j in range(7))

def forests():
    # A forest here has 14-10=4 components, each of order at most 11.
    types = [(1,0,(0,)), (0,1,())]
    for n in range(2,12):
        for T in nx.nonisomorphic_trees(n):
            col = nx.bipartite.color(T)
            seen = set()
            for color in (0,1):
                L = sorted(v for v in T if col[v] == color)
                R = sorted(set(T)-set(L))
                if max(len(L),len(R)) > 7:
                    continue
                def rooted(v,p):
                    return ("(" + "".join(sorted(rooted(w,v) for w in T[v] if w != p)) + ")")
                # An isomorphism taking a root on L to a root on L preserves both colors.
                key = min(rooted(v,None) for v in L)
                if key in seen:
                    continue
                seen.add(key)
                rows = tuple(sum(1 << j for j,w in enumerate(R) if T.has_edge(v,w)) for v in L)
                types.append((len(L),len(R),rows))
    types.sort(key=lambda t:(t[0]+t[1],t))
    def visit(start, rows, nr, nc, rem):
        if rem == 0:
            if nr == nc == 7:
                yield rows
            return
        for t in range(start,len(types)):
            r,c,data = types[t]
            if (r+c)*rem > 14-nr-nc:
                break
            if nr+r <= 7 and nc+c <= 7:
                yield from visit(t, rows+tuple(x<<nc for x in data),nr+r,nc+c,rem-1)
    yield from visit(0,(),0,0,4)

@lru_cache(None)
def one_flow(inside,outside,p,g):
    # Forbid I x Q, with p degree-3 and g degree-4 low vertices in Q.
    # Exact min-cut inequalities, maximizing demand within each equal-availability group.
    if min(inside+outside)<0 or sum(inside+outside)!=25:
        return False
    for i in range(len(inside)+1):
        for j in range(len(outside)+1):
            supply = (p*min(3,j) + g*min(4,j)
                      + (3-p)*min(3,i+j) + (4-g)*min(4,i+j))
            if sum(inside[:i])+sum(outside[:j]) > supply:
                return False
    return True

def margins(F):
    return tuple(5-pc(x) for x in F)

def initial(F):
    d = margins(F)
    # A mixed perfect matching needs positive demand at every high vertex.
    return min(d)>0 and one_flow((),tuple(sorted(d,reverse=True)),0,0)

def projections(F):
    # A size-sum-12 witness cannot contain BOTH a>0 low rows and b>0 low columns.
    # Let I,J be its high rows/columns, and p_a,p_b its low matching endpoints.
    # Expansion by 3 on the low rows and on the low columns implies
    # a+3 <= 7-|J|+p_a and b+3 <= 7-|I|+p_b.
    # The low matching gives p_a+p_b<=3, contradicting size sum 12.
    # Hence enumerate its pure high side U. Its full neighborhood is tight:
    # |N(U)|=|U|+3. Every private high neighbor supplies a singleton crossing.
    d = margins(F)
    T = transpose(F)
    opts = []
    for U in range(1,128):
        u = pc(U)
        H = sum(1<<j for j in range(7) if T[j]&U)
        h = pc(H)
        q = 4+h-u  # number of low columns absent from N(U)
        if not 0 <= q <= 7:
            continue
        cover = sum(1 << (7*i+j) for j in bits(H) if pc(T[j]&U)==1
                    for i in bits(T[j]&U))
        if not cover:
            continue
        di = tuple(sorted((d[i] for i in bits(U)), reverse=True))
        do = tuple(sorted((d[i] for i in bits(FULL^U)), reverse=True))
        ps = []
        for p in range(max(0,q-4),min(3,q)+1):
            g = q-p
            # The q omitted low columns have at most 7-u+p neighbors.
            if q and q+3 > 7-u+p:
                continue
            if one_flow(di,do,p,g):
                ps.append(p)
        if ps:
            opts.append((U,q,tuple(ps),cover))
    return opts

def tr_edges(m):
    return sum(1<<(7*(i%7)+i//7) for i in bits(m))

def union(opts):
    m = 0
    for *_,c in opts:
        m |= c
    return m

def main():
    stats = Counter()
    coverage = Counter()
    survivors = []
    for F in forests():
        assert len(F)==7 and sum(map(pc,F))==10
        stats["forests"] += 1
        T = transpose(F)
        if not initial(F) or not initial(T):
            stats["mixed margins or degree-zero matching obstruction"] += 1
            continue
        A,B = projections(F),projections(T)
        m = union(A) | tr_edges(union(B))
        coverage[pc(m)] += 1
        if pc(m)==10:
            survivors.append(F)
    return stats,coverage,survivors
'''
(work/"experiment.py").write_text(source)
sys.path.insert(0,str(work))
import experiment as ex
t=time.monotonic()
stats,coverage,survivors=ex.main()
(work/"survivors.txt").write_text("\n".join(" ".join(map(str,F)) for F in survivors))
print("work:",work)
print("forest counts:",dict(stats))
print("number of individually witnessable edges -> forests:",sorted(coverage.items()))
print("all ten individually:",len(survivors),"examples:",survivors[:3])
print("seconds:",round(time.monotonic()-t,2))
```
