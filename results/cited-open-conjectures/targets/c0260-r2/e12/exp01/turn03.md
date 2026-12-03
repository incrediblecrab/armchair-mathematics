```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from hashlib import sha256
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc

def test(K, mode):
    start = monotonic()
    n = sum(K)
    cycles, edges, prev, side = [], [], [], []
    for s,k in enumerate(K):
        a = len(edges)
        C = list(range(a,a+k))
        cycles.append(C)
        for i,v in enumerate(C):
            edges.append((v,C[(i+1)%k]))
            prev.append(C[i-1])
            side.append(s)
    opts, at, J, P, F = [None], [[] for _ in edges], [], [], []
    def add(key, *vs):
        b = len(opts)
        opts.append(key)
        for v in vs: at[v].append(b)
        return b
    for v in range(n):
        F.append(add(("F",v),v))
        if mode=="past":
            for c in range(2,6): P.append(add(("P",v,c),v))
    es = [tuple(sorted(e)) for e in edges]
    mates = [[] for _ in edges]
    for v,u in combinations(range(n),2):
        if (v,u) in es: continue
        b = add(("M",v,u),v,u)
        mates[v].append(u)
        if side[v]!=side[u]: J.append(b)
    B = len(opts)-1
    state = []
    for row in at:
        state.append(row[:])
        state.extend([-a,-b] for a,b in combinations(row,2))
    if mode=="pair":
        state.extend([j for j in J if j!=h] for h in J)
    else:
        state.append(P if mode=="past" else F)
    target = 2 if mode=="pair" else 1
    @lru_cache(None)
    def count(mask,t):
        if not mask: return int(t==target)
        bit = mask & -mask
        v,rest = bit.bit_length()-1,mask^bit
        total = count(rest,1 if mode=="root" else t)
        if mode=="past": total += 4*count(rest,1)
        for u in mates[v]:
            if rest&(1<<u):
                total += count(rest^(1<<u),min(target,t+int(side[v]!=side[u])))
        return total
    N = count((1<<n)-1,0)
    count.cache_clear()
    print("BEGIN",K,mode,"labeled",N,flush=True)

    def distances(E):
        L = nx.line_graph(nx.Graph(E))
        return {tuple(sorted(e)):{tuple(sorted(f)):d for f,d in ds.items()}
                for e,ds in nx.all_pairs_shortest_path_length(L,cutoff=2)}
    D = distances(edges)
    adj = [(i,j) for i,j in combinations(range(n),2) if D[es[i]].get(es[j])==1]
    near = [(i,j) for i,j in combinations(range(n),2) if es[j] in D[es[i]]]
    far = [(i,j) for i,j in combinations(range(n),2) if es[j] not in D[es[i]]]
    audit, past_audit = [None], {}
    for typ,v,*t in opts[1:]:
        if typ=="M":
            d = distances(edges+[(v,t[0])])
            z = [(i,j) for i,j in far if es[j] in d[es[i]]]
        elif typ=="P":
            if v not in past_audit:
                d = distances(edges+[(v,n),(n,n+1)])[(n,n+1)]
                past_audit[v] = [i for i in range(n) if es[i] in d]
            z = past_audit[v]
        else:
            z = [i for i,e in enumerate(edges) if v in e]
        audit.append(z)

    def X(i,c): return B+5*i+c
    wc = []
    for i in range(n):
        row = [X(i,c) for c in range(1,6)]
        wc.append(row)
        wc.extend([-a,-b] for a,b in combinations(row,2))
        for c in range(1,6):
            wc.append([-X(i,c),-X(prev[i],c)])
            if c>1: wc.append([-X(i,c),-X(prev[prev[i]],c)])
    for b,(typ,v,*t) in enumerate(opts[1:],1):
        inc = (v,prev[v])
        if typ=="F": wc.append([-b,X(v,1),X(prev[v],1)])
        elif typ=="P": wc.extend([-b,-X(i,t[0])] for i in inc)
        else:
            u = t[0]
            wc.extend([-b,-X(i,c),-X(j,c)] for i in inc for j in (u,prev[u])
                      for c in range(2,6))
    pref = top = B+5*n+1
    for C in cycles:
        enc = CardEnc.atleast([X(i,1) for i in C],len(C)//2,top_id=top)
        wc.extend([-pref]+r for r in enc.clauses)
        top = max(top,enc.nv)
    blocks, digest = [], sha256()
    last = monotonic()
    with Solver(name="m22",bootstrap_with=state) as A, Solver(name="m22",bootstrap_with=wc) as W:
        while A.solve():
            sel = {b for b in A.get_model() if 0<b<=B}
            assert all(len(sel.intersection(row))==1 for row in at)
            if not W.solve(assumptions=sorted(sel)+[pref]) and not W.solve(assumptions=sorted(sel)):
                print("SURVIVOR",K,mode,[opts[b] for b in sorted(sel)],flush=True)
                return False
            wm = set(W.get_model())
            w = tuple(next(c for c in range(1,6) if X(i,c) in wm) for i in range(n))
            assert all(w[i]!=w[j] for i,j in adj)
            assert all(w[i]==1 or w[i]!=w[j] for i,j in near)
            S = [{w[i],w[prev[i]]}-{1} for i in range(n)]
            cl, independent = [], []
            for b,(typ,v,*t) in enumerate(opts[1:],1):
                z = audit[b]
                if typ=="F":
                    bad = len(S[v])>1
                    alt = sum(w[i]>1 for i in z)>1
                elif typ=="P":
                    bad = t[0] in S[v]
                    alt = any(w[i]==t[0] for i in z)
                else:
                    bad = bool(S[v]&S[t[0]])
                    alt = any(w[i]==w[j]!=1 for i,j in z)
                if bad: cl.append(b)
                if alt: independent.append(b)
            assert cl==independent and sel.isdisjoint(cl)
            blocks.append(cl)
            digest.update(("".join(map(str,w))+"\n").encode())
            A.add_clause(cl)
            if monotonic()-last>15:
                print("COVERING",K,len(blocks),round(monotonic()-start,1),flush=True)
                last = monotonic()
    print("COVER",K,mode,len(blocks),"sec",round(monotonic()-start,2),flush=True)
    cnf = state+blocks
    with Solver(name="g3",bootstrap_with=cnf,with_proof=True) as G:
        assert not G.solve()
        proof = G.get_proof() or []
    steps = 0
    with Solver(name="m22",bootstrap_with=cnf) as U:
        for line in proof+["0"]:
            if line.startswith("d"): continue
            row = list(map(int,line.split()))
            assert row[-1]==0
            c = row[:-1]
            consistent,_ = U.propagate(assumptions=[-x for x in c])
            assert not consistent, ("non-RUP",K,steps,c)
            steps += 1
            if not c: break
            U.add_clause(c)
        else: raise AssertionError("no checked contradiction")
    print("CLOSED",K,mode,"states",N,"words",len(blocks),"RUP",steps,
          "sha256",digest.hexdigest(),"sec",round(monotonic()-start,2),flush=True)
    return True

start = monotonic()
jobs = [((9,),"past"),((10,),"past"),((10,),"root")]
jobs += [((a,s-a),"pair") for s in (12,14,16) for a in range(3,s//2+1,2)]
for K,mode in jobs:
    if monotonic()-start>215:
        print("DEFERRED from",K,mode,flush=True)
        break
    if not test(K,mode): break
```
