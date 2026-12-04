```python
from collections import Counter
from functools import cache
from math import isqrt
import networkx as nx
import sympy as sp

Q = 10**16

@cache
def w(a, b):
    return isqrt(Q*Q//(a*b))

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def certificate(n, chords, S):
    G = nx.cycle_graph(n)
    G.add_edges_from(chords)
    G.add_edges_from((v,n+v) for v in S)
    counts = Counter(tuple(sorted((G.degree[u],G.degree[v]))) for u,v in G.edges)
    ecc = Counter(nx.eccentricity(G).values())
    r = min(ecc)
    gap = sum(c/sp.sqrt(a*b) for (a,b),c in counts.items())-r
    return r, sorted(ecc.items()), sorted(counts.items()), gap

def search(n, span):
    # Every pair of hubs is dihedrally equivalent to (0,j) with j <= n/2.
    full = (1<<n)-1
    rim = [(i,(i+1)%n) for i in range(n)]
    best = [None,None]  # chorded base; radius-increasing leaf extension
    cap = [Q,Q]         # only seek gaps <= 1, including all violations
    stats = Counter()

    def record(t, lo, m, j, chords, S, r):
        hi = lo+m  # each individual summand loses less than 1 grid unit
        if lo > cap[t]:
            return
        if lo <= 0:
            cert = certificate(n,chords,S)
            assert cert[0] == r
            if cert[-1].is_negative:
                print("COUNTEREXAMPLE",n,chords,S,cert,flush=True)
                raise SystemExit
            assert cert[-1].is_nonnegative
        if best[t] is None or lo < best[t][0]:
            best[t] = (lo,hi,j,tuple(chords),tuple(S),r)
        cap[t] = min(cap[t],hi)

    for j in range(1,n//2+1):
        J = 1<<j
        # Reflection v -> j-v interchanges the hubs. Thus x >= y suffices
        # for the two spoke-subset indices, even when the allowed arcs overlap.
        targets = [v for v in range(1,n) if v != j and 2 <= min(v,n-v) <= span]
        pats = []
        for mask in range(1<<len(targets)):
            p = tuple(targets[k] for k in bits(mask))
            q = tuple((j-v)%n for v in p)
            pats.append((p,sum(1<<v for v in p),q,sum(1<<v for v in q)))
        for x,(p,P,_,__) in enumerate(pats):
            for _,__,q,T in pats[:x+1]:
                for bridge in range(1+int(2 <= j <= span)):
                    if not (P or T or bridge):
                        continue
                    stats["base parameter cases"] += 1
                    N0 = P | (J if bridge else 0)
                    Nj = T | bridge
                    def eccentricity(i):
                        ball = 1<<i
                        e = 0
                        while ball != full:
                            b = ball
                            ball |= ((b<<1)&full) | (b>>(n-1)) | (b>>1) | ((b&1)<<(n-1))
                            if b & 1: ball |= N0
                            if b & J: ball |= Nj
                            if b & N0: ball |= 1
                            if b & Nj: ball |= J
                            e += 1
                        return e, full ^ b

                    chords = [(0,v) for v in p]+[(j,v) for v in q]+([(0,j)] if bridge else [])
                    edges = rim+chords
                    d = [2]*n
                    for a,b in chords:
                        d[a] += 1
                        d[b] += 1
                    lo0 = sum(w(d[a],d[b]) for a,b in edges)
                    e0 = eccentricity(0)
                    ej = eccentricity(j)
                    rmax = min(e0[0],ej[0])
                    # One leaf per selected rim vertex can raise radius by at most one;
                    # adding a leaf strictly increases R, regardless of earlier leaves.
                    if lo0-rmax*Q > max(cap[0],Q+cap[1]):
                        continue
                    rows = [e0 if i==0 else ej if i==j else eccentricity(i) for i in range(n)]
                    r = min(e for e,F in rows)
                    gap0 = lo0-r*Q
                    record(0,gap0,len(edges),j,chords,(),r)
                    if gap0-Q > cap[1]:
                        continue
                    Fs = sorted({F for e,F in rows if e==r},key=int.bit_count)
                    # Supersets of another farthest set impose no new condition.
                    need = []
                    for F in Fs:
                        if not any((U&F)==U for U in need):
                            need.append(F)
                    seen = set()
                    def extend(mask):
                        if mask in seen:
                            return
                        seen.add(mask)
                        S = tuple(bits(mask))
                        ds = d.copy()
                        for v in S:
                            ds[v] += 1
                        lo = (sum(w(ds[a],ds[b]) for a,b in edges)
                              + sum(w(1,ds[v]) for v in S) - (r+1)*Q)
                        if lo > cap[1]:
                            return
                        for F in need:
                            if not F&mask:
                                for v in bits(F):
                                    extend(mask | (1<<v))
                                return
                        stats["radius-raising sets reaching record check"] += 1
                        record(1,lo,len(edges)+len(S),j,chords,S,r+1)
                    extend(0)

    print("rim",n,"maximum cyclic chord span",span,dict(stats))
    for label,rec in zip(("base","raised radius"),best):
        if rec is None:
            print(label,"all gaps > 1")
        else:
            lo,hi,j,ch,S,r = rec
            cert = certificate(n,ch,S)
            assert cert[0] == r
            print(label,"minimum bracket numerators",lo,hi,"over",Q,
                  "hubs",(0,j),"chords",ch,"leaves",S,
                  "rad, ecc histogram, degree pairs, exact witness gap",cert)
    print(flush=True)

for args in ((12,6),(14,5),(18,4),(24,4),(32,4)):
    search(*args)
```
