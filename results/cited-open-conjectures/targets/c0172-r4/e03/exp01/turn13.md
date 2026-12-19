```python
from collections import Counter
from itertools import combinations, product
from time import monotonic
from pysat.solvers import Solver

# Larger irreducible disks: an inner wheel with an annulus of boundary fans.
# t[i] counts degree-3 boundary vertices between successive fan junctions.
def ring(t):
    k = len(t)
    p = tuple(range(1,1+k))
    junction = tuple(range(1+k,1+2*k))
    nxt = 1+2*k
    F,B = [],[]
    for i,d in enumerate(t):
        j = (i+1)%k
        run = [junction[i], *range(nxt,nxt+d), junction[j]]
        nxt += d
        B.extend(run[:-1])
        F.extend([(0,p[i],p[j]), (p[i],p[j],junction[j])])
        F.extend((p[i],v,w) for v,w in zip(run,run[1:]))
    return tuple(B),tuple(F)

def canonical_word(t):
    return min(q[i:]+q[:i] for q in (t,t[::-1]) for i in range(len(t)))

def solve(B,F,deadline):
    n,m = 1+max(map(max,F)),len(F)
    N = [set() for _ in range(n)]
    I = [[] for _ in range(n)]
    for i,f in enumerate(F):
        for v in f:
            I[v].append(i)
            N[v].update(set(f)-{v})
    rim = set(B)
    assert all(len(N[v]&rim)==2 for v in B)
    assert m==2*n-2-len(B)
    capped = [q.copy() for q in N]+[rim]
    for v in B: capped[v].add(n)
    assert all(len(q&capped[w])==2 for v,q in enumerate(capped) for w in q if v<w)

    x = lambda v,c: 1+4*v+c
    R = [4*n+1+i for i in range(m)]
    G = [4*n+1+m+v for v in range(n)]
    P = [1+i for i in range(m)]
    U = [1+m+v for v in range(n)]
    E = [1+m+n+i for i in range(len(B))]
    icnf,ocnf = [[x(0,0)]],[]
    for v in range(n):
        icnf.append([x(v,c) for c in range(4)])
        icnf.extend([-x(v,a),-x(v,b)] for a,b in combinations(range(4),2))
        for S in combinations(range(4),min(3,len(N[v]))-1):
            icnf.append([-G[v]]+[x(w,c) for w in N[v] for c in range(4) if c not in S])
        ocnf.append([U[v]]+[P[i] for i in I[v]])
        ocnf.extend([-U[v],-P[i]] for i in I[v])
    for i,f in enumerate(F):
        for a,b in combinations(f,2):
            icnf.extend([-R[i],-x(a,c),-x(b,c)] for c in range(4))
        # Saturate: mark every face disjoint from the untouched set.
        # This leaves that set unchanged and only strengthens the requirements.
        ocnf.append([P[i]]+[U[v] for v in f])
    # On a chordless boundary a nonconsecutive set of untouched rim vertices
    # can all be ears of the outside triangulation. No new neighbor at any
    # such vertex. Apply Theorem 1.5 and recanonicalize the marked centers.
    # For two opposite ears of a quadrilateral, just add their common diagonal.
    ocnf.append(E)
    for i,e in enumerate(E):
        for v in (B[i],B[(i+1)%len(B)]): ocnf.append([-e,U[v]])

    def witness(inner):
        pos = set(inner.get_model())
        return [next(c for c in range(4) if x(v,c) in pos) for v in range(n)]
    def bad(C):
        return ([i for i,f in enumerate(F) if len({C[v] for v in f})<3],
                [v for v,q in enumerate(N) if len({C[w] for w in q})<min(3,len(q))])

    with Solver(name='g4',bootstrap_with=icnf) as inner, Solver(name='g4',bootstrap_with=ocnf) as outer:
        if inner.solve(assumptions=R+G):
            assert bad(witness(inner))==([],[])
            return 'universal',1
        rounds = 0
        while outer.solve():
            if monotonic()>deadline: return 'timeout',rounds
            O = set(outer.get_model())
            M = [i for i in range(m) if P[i] in O]
            untouched = [v for v in range(n) if U[v] in O]
            assert set(untouched)==set(range(n))-{v for i in M for v in F[i]}
            assert set(M)=={i for i,f in enumerate(F) if not set(f).intersection(untouched)}
            assert any(B[i] in untouched and B[i-1] in untouched for i in range(len(B)))
            sr,sg = [R[i] for i in M],[G[v] for v in untouched]
            if not any(inner.solve(assumptions=t) for t in (R+sg,sr+G,sr+sg)):
                edges = sorted({tuple(sorted(e)) for f in F for e in combinations(f,2)})
                print("CANDIDATE outer",B,"core edges",edges,"marks",[F[i] for i in M],flush=True)
                return 'candidate',rounds
            C = witness(inner)
            bf,bv = bad(C)
            block = [P[i] for i in bf]+[U[v] for v in bv]
            assert not O.intersection(block)
            A = [q.copy() for q in N]
            for i in M:
                S = {C[w] for w in F[i]}
                assert len(S)==3
                for w in F[i]: A[w].add(len(C))
                A.append(set(F[i]))
                C.append(6-sum(S))
            assert all(len({C[w] for w in q})>=min(3,len(q)) for q in A)
            outer.add_clause(block)
            rounds += 1
        return 'covered',rounds

# Exhaust all bracelets with 4..8 fans and t[i] in {0,1,2,3} to core
# order 30, then test longer periodic/nonperiodic stress instances.
jobs = set()
for k in range(4,9):
    for t in product(range(4),repeat=k):
        if 1+2*k+sum(t)<=30 and t==canonical_word(t): jobs.add(t)
larger = set()
for k in (9,12,16,24):
    for motif in ((0,1),(1,2),(2,3),(3,0),(1,1,2),(0,1,3,2),(4,3,4,0),(0,)):
        t = tuple(motif[i%len(motif)] for i in range(k))
        larger.add(canonical_word(t))
    for j in range(8):
        s = 71+j
        a = []
        for i in range(k):
            s = (1664525*s+1013904223)&0xffffffff
            a.append(s>>30)
        larger.add(canonical_word(tuple(a)))
start = monotonic()
for label,words in (('stress',larger),('exhaustive',jobs)):
    H = Counter()
    marks = total = 0
    hardest = None
    for t in sorted(words,key=lambda t:(1+2*len(t)+sum(t),t)):
        B,F = ring(t)
        status,k = solve(B,F,start+277)
        if status in ('timeout','candidate'):
            print(status,"word",t,"rounds",k,flush=True)
            break
        H[status]+=1
        total+=k
        marks+=1<<len(F)
        if hardest is None or k>hardest[0]: hardest=(k,t)
    print(label,"completed",sum(H.values()),"of",len(words),"status",dict(H),
          "marked instances",marks,"witnesses",total,"hardest",hardest,
          "elapsed",round(monotonic()-start,1),flush=True)
    if sum(H.values())<len(words): break
```
