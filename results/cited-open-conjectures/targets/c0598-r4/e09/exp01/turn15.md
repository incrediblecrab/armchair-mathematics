```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [s | (((m>>i)&1)<<len(A)) for i,s in enumerate(A)] + [m]

def pathsets(A,k):
    def rec(i,left,avail,used):
        if left==1:
            if i>start:
                yield used
            return
        for j in bits(A[i]&avail):
            yield from rec(j,left-1,avail&~A[i],used|(1<<j))
    for start in range(len(A)):
        yield from rec(start,k,((1<<len(A))-1)^(1<<start),1<<start)

B = [12,12,3,3]
for m in (3,12,48,15,3,12):
    B = add(B,m)
assert not list(pathsets(B,6))
types = [[m for m in range(1024) if (m&112)==a
          and (a or all(m&15==B[j]&15 for j in bits(m&896)))
          and not next(pathsets(add(B,m),6),0)] for a in (0,48)]
compat = {}
for a,b in combinations_with_replacement(sorted(types[0]+types[1]),2):
    A = add(B,a)
    compat[a,b] = sum(1<<e for e in range(2)
        if (not e or a&48 or b&48 or a&15==b&15)
        and not next(pathsets(add(A,b|(e<<10)),6),0))
print("one_vertex_type_counts neutral,shared",list(map(len,types)),flush=True)

# Exact joint graph-and-invariant SAT. W(a,b,r) is any post-fixed
# evasion set, not a prescribed positional strategy. Universal cop
# moves are factored one coordinate at a time; the existential robber
# reply is chosen only AFTER BOTH new cop coordinates are fixed.
def search(nshared,nneutral,budget):
    n = 10+nshared+nneutral
    H = [0,1,2,3]+list(range(7,n))
    pairs = list(combinations_with_replacement(range(n),2))
    t0 = monotonic()
    cnf = [[1]]
    nv = 1
    def var():
        nonlocal nv
        nv += 1
        return nv
    def put(*lits):
        if 1 not in lits:
            cnf.append([l for l in lits if l!=-1])
    C = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1):
            if i==j:
                z=1
            elif i<10:
                z=1 if B[i]>>j&1 else -1
            elif j in (4,5,6):
                z=1 if j!=6 and i<10+nshared else -1
            else:
                z=var()
            C[i][j]=C[j][i]=z
    doms = [types[int(i<10+nshared)] for i in range(10,n)]
    sels = []
    for i,dom in enumerate(doms,10):
        ss = {m:var() for m in dom}
        put(*ss.values())
        for m,z in ss.items():
            for j in range(10):
                put(-z,C[i][j] if m>>j&1 else -C[i][j])
        for j,tt in enumerate(sels,10):
            for m,u in ss.items():
                for p,v in tt.items():
                    if j==i-1 and dom==doms[j-10] and p>m:
                        put(-u,-v)
                        continue
                    ok = compat[min(m,p),max(m,p)]
                    if not ok:
                        put(-u,-v)
                    elif ok!=3:
                        put(-u,-v,C[i][j] if ok==2 else -C[i][j])
        sels.append(ss)
    W = {}
    def key(a,b,r):
        return (a,b,r) if a<=b else (b,a,r)
    for a,b in pairs:
        for r in H:
            z = -1 if 1 in (C[a][r],C[b][r]) else var()
            W[a,b,r]=z
            if z!=-1:
                put(-z,-C[a][r])
                put(-z,-C[b][r])
        put(*(W[a,b,r] for r in H))
    put(W[4,5,7])
    U = {}
    for a,b in pairs:
        for r in H:
            opts = []
            for s in H:
                z = W[a,b,s]
                e = C[r][s]
                if z==-1 or e==-1:
                    continue
                if e==1:
                    opts.append(z)
                else:
                    t=var()
                    opts.append(t)
                    put(-t,e)
                    put(-t,z)
            if not opts:
                q=-1
            elif len(opts)==1:
                q=opts[0]
            else:
                q=var()
                put(-q,*opts)
            U[a,b,r]=q
    for b in range(n):
        for i in range(n):
            for r in H:
                src = [(W[key(a,b,r)],C[a][i]) for a in range(n)
                       if W[key(a,b,r)]!=-1 and C[a][i]!=-1]
                if not src:
                    continue
                z=var()
                for w,e in src:
                    put(-w,-e,z)
                for j in range(n):
                    if C[b][j]!=-1:
                        put(-z,-C[b][j],U[key(i,j,r)])
    lazy=iters=0
    with Solver(name='g4',bootstrap_with=cnf) as sol:
        while monotonic()-t0<budget:
            sol.conf_budget(18000)
            sat=sol.solve_limited()
            if sat is None:
                continue
            if not sat:
                print("UNSAT",nshared,nneutral,"variables",nv,"initial_clauses",len(cnf),
                      "lazy_P6",lazy,"models",iters,"seconds",round(monotonic()-t0,1),flush=True)
                return
            iters+=1
            yes=set(z for z in sol.get_model() if z>0)
            A=[sum(1<<j for j in range(n) if i!=j and C[i][j] in yes) for i in range(n)]
            forbidden=list(pathsets(A,6))
            if not forbidden:
                seq=tuple(A[i]&((1<<i)-1) for i in range(10,n))
                rows={(a,b):sum(1<<r for r in H if W[a,b,r] in yes) for a,b in pairs}
                assert rows[4,5]&128 and all(rows.values())
                closed=[s|(1<<i) for i,s in enumerate(A)]
                checks=0
                for (a,b),rr in rows.items():
                    for i in bits(closed[a]):
                        for j in bits(closed[b]):
                            reply=rows[min(i,j),max(i,j)]
                            assert all(reply&closed[r] for r in bits(rr))
                            checks+=rr.bit_count()
                print("EXACT_ROOT_XY_SEED",nshared,nneutral,seq,
                      "P5,P6",len(list(pathsets(A,5))),len(forbidden),
                      "invariant_states",sum(s.bit_count() for s in rows.values()),
                      "verified_transitions",checks,"xx_row",rows[4,4],
                      "yy_row",rows[5,5],flush=True)
                return
            for S in forbidden:
                clause=[-C[i][j] if A[i]>>j&1 else C[i][j]
                        for i,j in combinations(bits(S),2) if abs(C[i][j])!=1]
                assert clause
                sol.add_clause(clause)
                lazy+=1
        print("INCONCLUSIVE",nshared,nneutral,"models",iters,"lazy",lazy,
              "conflicts",sol.accum_stats()['conflicts'],flush=True)

for sh,ne,sec in [(3,2,28),(4,1,28),(5,0,24),(3,4,36),(4,3,36),
                  (5,2,36),(6,1,32),(7,0,26)]:
    search(sh,ne,sec)
```
