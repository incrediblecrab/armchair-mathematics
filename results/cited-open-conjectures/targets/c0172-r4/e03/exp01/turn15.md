```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver

# Structural pruning for the original marking search: can an obstruction
# have maximum degree <= 2 in the graph induced by the untouched vertices?
# Construct a coloring, without requiring the original core to be proper.
start = monotonic()
colors = range(4)

def order_component(A, v):
    seen, todo = {v}, [v]
    for a in todo:
        for b in A[a]:
            if b not in seen:
                seen.add(b)
                todo.append(b)
    ends = [a for a in seen if len(A[a])<2]
    cycle = not ends
    q = [min(ends or seen)]
    while len(q)<len(seen):
        q.append(min(A[q[-1]]-set(q)))
    return cycle,q

def listcolor(A, L):
    # Exact path/cycle list coloring, including merged parallel inequalities.
    ans = {}
    for v in A:
        if v in ans: continue
        cycle,q = order_component(A,v)
        for a in colors:
            if not (L[q[0]]>>a)&1: continue
            paths = {a:(a,)}
            for w in q[1:]:
                paths = {b:p+(b,) for c,p in paths.items() for b in colors
                         if c!=b and (L[w]>>b)&1}
            p = next((p for c,p in paths.items() if not cycle or c!=a),None)
            if p is not None:
                ans.update(zip(q,p))
                break
        else:
            raise AssertionError(("uncolorable lists",q,L))
    return ans

@lru_cache(None)
def palette(n):
    return [[1+4*v+c for c in colors] for v in range(n)] + [
        [-1-4*v-a,-1-4*v-b] for v in range(n) for a,b in combinations(colors,2)]

def construct(N,F,U):
    n = len(N)
    D = {v:N[v]&U for v in U}
    assert all(len(q)<=2 for q in D.values())
    ext = {v:sorted(N[v]-U)[:3-len(D[v])] for v in U}
    chosen = {v:sorted(D[v])+ext[v] for v in U}
    E = {(a,b) for a in range(n) if a not in U for b in N[a]-U if a<b}
    def clique(q):
        E.update(combinations(sorted(q),2))

    # Odd-position vertices of a path become constraint centers. Delete
    # their unused spokes and replace their <=3-spoke stars by cliques.
    # An even-length path's last endpoint is omitted from its predecessor's
    # star: its own color can be assigned later. Use its site instead to
    # join its two selected outside neighbors. All retained stars are
    # disjoint at their centers, so these replacements preserve planarity.
    groups,done = [],set()
    for v in sorted(U):
        if v in done: continue
        cycle,q = order_component(D,v)
        groups.append((cycle,q))
        done.update(q)
        if cycle: continue
        last = q[-1] if len(q)%2==0 else None
        for w in q[::2]:
            clique([a for a in chosen[w] if a!=last])
        if last is not None: clique(ext[last])

    cnf = palette(n)+[[-1-4*a-c,-1-4*b-c] for a,b in E for c in colors]
    with Solver(name='g4',bootstrap_with=cnf) as s:
        assert s.solve(assumptions=[1])
        pos = set(s.get_model())
        C = [next(c for c in colors if 1+4*v+c in pos) for v in range(n)]
    for cycle,q in groups:
        if not cycle and len(q)%2==0:
            z = q[-1]
            C[z] = min(set(colors)-{C[a] for a in chosen[q[-2]] if a!=z})
        unknown = q if cycle else q[::2]
        A = {v:set() for v in unknown}
        L = {v:15 for v in unknown}
        for v in (q if cycle else q[1::2]):
            avoid = {C[w] for w in ext[v]}
            assert len(avoid)==len(ext[v])
            for w in D[v]:
                for c in avoid: L[w] &= ~(1<<c)
            if len(D[v])==2:
                a,b = D[v]
                A[a].add(b)
                A[b].add(a)
        Cpart = listcolor(A,L)
        for v,c in Cpart.items(): C[v]=c
    assert all(len({C[w] for w in N[v]})>=min(3,len(N[v])) for v in U)
    assert all(len({C[w] for w in f})==3 for f in F if U.isdisjoint(f))
    return C,groups

# Exhaust the abstract list constraints up to eight edges, quotienting
# anchor-color permutations only. A missing anchor is a fifth symbol.
def labelwords(k,used=0):
    if not k:
        yield ()
        return
    for a in [-1,*range(min(4,used+1))]:
        for w in labelwords(k-1,max(used,a+1)):
            yield (a,)+w

tests = Counter()
for k in range(1,9):
    for w in labelwords(k):
        for cyclic in (False,True):
            if cyclic and k<2: continue
            n = k if cyclic else k+1
            A = {i:set() for i in range(n)}
            L = {i:15 for i in range(n)}
            for i,c in enumerate(w):
                j=(i+1)%n
                A[i].add(j)
                A[j].add(i)
                if c>=0:
                    L[i]&=~(1<<c)
                    L[j]&=~(1<<c)
            for ban in ([0] if cyclic else [s for s in range(16) if s.bit_count()<=2]):
                domain = L.copy()
                domain[n-1] &= ~ban
                sol = listcolor(A,domain)
                assert all((domain[i]>>c)&1 and all(sol[j]!=c for j in A[i])
                           for i,c in sol.items())
                tests[cyclic]+=1
print("abstract path and cycle checks",dict(tests),"elapsed",round(monotonic()-start,1),flush=True)

def rotation(F):
    s=[{} for _ in range(1+max(map(max,F)))]
    for a,b,c in F:
        s[a][b],s[b][c],s[c][a]=c,a,b
    R=[]
    for t in s:
        w=next(iter(t))
        q=[w]
        while t[q[-1]]!=w: q.append(t[q[-1]])
        assert len(q)==len(t)
        R.append(q)
    return R

def key(R,root=None):
    D=list(map(len,R))
    cnt=Counter(D)
    d=min(cnt,key=lambda k:(cnt[k],k))
    roots=[root] if root is not None else [v for v in range(len(R)) if D[v]==d]
    flags=[(D[w],D[q[(j+h)%len(q)]],a,j,h)
           for a in roots for q in (R[a],) for j,w in enumerate(q) for h in (-1,1)]
    pre=min(flags)[:2]
    best=None
    for db,dc,a,j,h in flags:
        if (db,dc)!=pre: continue
        order,par,ids=[a],[R[a][j]],{a:0}
        code=bytearray()
        for i,v in enumerate(order):
            q=R[v]
            b=q.index(par[i])
            code.append(len(q))
            for z in range(len(q)):
                w=q[(b+h*z)%len(q)]
                if w not in ids:
                    ids[w]=len(order)
                    order.append(w)
                    par.append(v)
                code.append(ids[w])
        if best is None or code<best: best=code
    return bytes(best)

def grow(P):
    seen={}
    for F in P:
        R=rotation(F)
        n=len(R)
        for i,(a,b,c) in enumerate(F):
            T=F[:i]+F[i+1:]+((a,b,n),(b,c,n),(c,a,n))
            seen.setdefault(key(rotation(T)),T)
        for v,q in enumerate(R):
            d=len(q)
            for s in range(3,min(4,d)+1):
                if d+2-s<s: continue
                for j in range(d):
                    p=(q+q)[j:j+s]
                    if d+2-s==s and p[0]>p[-1]: continue
                    rm={frozenset((v,x,y)) for x,y in zip(p,p[1:])}
                    T=tuple(f for f in F if frozenset(f) not in rm)
                    T+=tuple((n,x,y) for x,y in zip(p,p[1:]))+((v,p[0],n),(v,n,p[-1]))
                    seen.setdefault(key(rotation(T)),T)
    return list(seen.values())

P=[((0,1,2),(1,0,3),(0,2,3),(2,1,3))]
grand=Counter()
for n,expected in enumerate((1,1,2,5,14,50,233),3):
    if n>3: P=grow(P)
    assert len(P)==expected
    H=Counter()
    for sphere in P:
        R=rotation(sphere)
        seen=set()
        for a,q in enumerate(R):
            if not 4<=len(q)<n: continue
            ident=key(R,a)
            if ident in seen: continue
            seen.add(ident)
            F=[tuple(v-(v>a) for v in f) for f in sphere if a not in f]
            B={v-(v>a) for v in q}
            N=[set() for _ in range(n)]
            fbits=[sum(1<<v for v in f) for f in F]
            for f in F:
                for v in f: N[v].update(set(f)-{v})
            # Mobius inversion: W[t] is the number of face markings
            # whose union of corner vertices is exactly t.
            W=[1<<sum(s&t==s for s in fbits) for t in range(1<<n)]
            for i in range(n):
                b=1<<i
                for t in range(1<<n):
                    if t&b: W[t]-=W[t^b]
            assert min(W)>=0 and sum(W)==1<<len(F)
            H["cores"]+=1
            for t,weight in enumerate(W):
                if not weight: continue
                H["markings"]+=weight
                U={v for v in range(n) if not (t>>v)&1}
                if any(len(N[v]&U)>2 for v in U): continue
                C,groups=construct(N,F,U)
                # Check the saturated representative on the real expanded
                # graph. Every other marking with this U has the same
                # untouched tests and marks only faces already rainbow.
                A=[s.copy() for s in N]
                marked=[f for f in F if U.isdisjoint(f)]
                assert set(range(n))-set().union(*(set(f) for f in marked))==U
                for f in marked:
                    S={C[v] for v in f}
                    assert len(S)==3
                    for v in f: A[v].add(len(C))
                    A.append(set(f))
                    C.append(6-sum(S))
                assert all(len({C[w] for w in s})>=min(3,len(s)) for s in A)
                H["constructed"]+=weight
                H["distinct U checked"]+=1
                if U-B: H["with untouched interior"]+=weight
                if any(cyc for cyc,p in groups): H["with cycle"]+=weight
                if any(not cyc and len(p)>=4 for cyc,p in groups): H["with long path"]+=weight
    grand.update(H)
    print("order",n,dict(H),"elapsed",round(monotonic()-start,1),flush=True)
print("totals",dict(grand))
```
