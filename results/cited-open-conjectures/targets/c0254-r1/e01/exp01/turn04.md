```python
from functools import lru_cache
from itertools import combinations
from pysat.card import CardEnc
from pysat.solvers import Solver

# Seek a shorter certificate with BOTH ports white in every local witness.
# Use reverse recursion: every state returns the bitset of all masks for
# which the remaining edges can still be assigned their slots.
def witnesses(mid):
    k,n,L,R = (5,12,10,11) if mid else (14,10,0,4)
    nm = 1 << k
    full = (1 << nm)-1
    optional = [(full//((1 << (1 << j))+1)) << (1 << j) for j in range(k)]
    edges = []
    def add(u,v,m):
        edges.append((1<<u,1<<v,m))
    for i in range(5):
        j = (i+1)%5
        if mid and i in (0,2):
            p = 10+i//2
            add(i,p,0)
            add(p,j,0)
        elif mid or i!=4:
            add(i,j,full if mid else optional[5+i])
        add(i,5+i,optional[i])
        add(5+i,5+(i+2)%5,0 if mid else optional[9+i])

    live = [0]*(len(edges)+1)
    for i in reversed(range(len(edges))):
        u,v,m = edges[i]
        live[i] = live[i+1]|u|v
    def cover(c):
        @lru_cache(None)
        def f(i,used):
            if i==len(edges):
                return full
            u,v,m = edges[i]
            eq = bool(c&u)==bool(c&v)
            def tail(extra):
                return f(i+1,(used|extra)&live[i+1])
            a = b = 0
            if m!=full:
                if not eq:
                    a = tail(0)
                elif not used&(u|v):
                    a = tail(u|v)
            if m:
                if eq:
                    b = tail(0)
                else:
                    if not used&u:
                        b |= tail(u)
                    if not used&v:
                        b |= tail(v)
            return (a&(full^m)) | (b&m)
        z = f(0,0)
        f.cache_clear()
        return z

    colors = [sum(1<<v for v in black)
              for black in combinations(sorted(set(range(n))-{L,R}),(n-2)//2)]
    return {c:cover(c) for c in colors}

def small_certificate(label,ws,nm):
    full = (1<<nm)-1
    selected = {}
    for c in sorted(ws,key=lambda c:(-(ws[c]&full).bit_count(),c)):
        v = ws[c]&full
        if v and not any(v&w==v for w in selected.values()):
            selected[c] = v
    cs = list(selected)
    bits = [m.to_bytes(nm//8,"little") for m in selected.values()]
    clauses = {tuple(j for j,b in enumerate(bits,1) if b[i>>3] & (1<<(i%8)))
               for i in range(nm)}
    assert () not in clauses
    for limit in range(1,len(cs)+1):
        bound = CardEnc.atmost(list(range(1,len(cs)+1)),limit).clauses
        with Solver(name='g3',bootstrap_with=sorted(clauses)+bound) as solver:
            if not solver.solve():
                continue
            model = set(solver.get_model())
        remaining = full
        cert = []
        for j,c in enumerate(cs,1):
            if j in model:
                cert.append((hex(c),(remaining&selected[c]).bit_count()))
                remaining &= ~selected[c]
        assert not remaining and len(cert)==limit
        print(label,"minimum equal-white-port certificate size",limit,
              "(black set in hex, newly covered masks)",cert)
        break

general = witnesses(False)
small_certificate("spokes",general,32)
small_certificate("all 14 edges",general,16384)
small_certificate("outer-midpoint ports",witnesses(True),32)
```
