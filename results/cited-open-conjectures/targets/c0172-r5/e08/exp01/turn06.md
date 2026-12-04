```python
from itertools import product, combinations
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver

# Target the two sectors whose unmarked triples forced the strongest color
# relations in the research log. Allow either orientation independently,
# all subsets of triangle marks, and the proposed fan on every rim subpath.
sectors = [
    "065 076 017 167 126 236 346 486 458 568",
    "065 076 017 167 126 286 258 235 345 568",
]
sectors = [[tuple(map(int,t)) for t in s.split()] for s in sectors]
start = monotonic()

def orbit(word):
    rev = tuple(t ^ 1 for t in reversed(word))
    return {s[j:]+s[:j] for s in (word,rev) for j in range(len(s))}

def disk(word):
    k=len(word)
    F=[]
    for i,t in enumerate(word):
        j=(i+1)%k
        V=[0,1+i,1+k+i,1+2*k+i,1+k+j,1+j,
           1+3*k+3*i,2+3*k+3*i,3+3*k+3*i]
        if t&1:
            V[1],V[5]=V[5],V[1]
            V[2],V[4]=V[4],V[2]
        F.extend(tuple(V[x] for x in tri) for tri in sectors[t//2])
    return F,tuple(x for i in range(k) for x in (1+k+i,1+2*k+i))

def neighbors(F):
    N=[set() for _ in range(1+max(max(t) for t in F))]
    for a,b,c in F:
        assert len({a,b,c})==3
        N[a].update((b,c)); N[b].update((a,c)); N[c].update((a,b))
    return N

def plane(F,O):
    faces=list(F)+[O]
    N=neighbors(F)
    assert all(len(set(t))==len(t) for t in faces)
    E=Counter(tuple(sorted((a,b))) for t in faces for a,b in zip(t,t[1:]+t[:1]))
    assert set(E.values())=={2} and len(N)-len(E)+len(faces)==2
    for v,ns in enumerate(N):
        link=defaultdict(list)
        for t in faces:
            if v in t:
                j=t.index(v); a=t[j-1]; b=t[(j+1)%len(t)]
                link[a].append(b); link[b].append(a)
        assert set(link)==ns and all(len(z)==2 for z in link.values())
        seen=set(); stack=[next(iter(ns))]
        while stack:
            a=stack.pop()
            if a not in seen:
                seen.add(a); stack.extend(link[a])
        assert seen==ns

def assembled(F,O,P,marks,A=None):
    n=1+max(max(t) for t in F)
    col=None if A is None else list(A)
    out=[]
    def tip(a,b,c):
        nonlocal n
        if col is not None:
            assert len({col[a],col[b],col[c]})==3
            col.append(6-col[a]-col[b]-col[c])
        out.extend(((a,b,n),(b,c,n),(c,a,n)))
        n+=1
    for j,t in enumerate(F):
        if j in marks: tip(*t)
        else: out.append(t)
    w=n; n+=1
    if col is not None: col.append(3)
    for a,b in zip(P,P[1:]): tip(a,b,w)
    j=O.index(P[-1])
    outer=(w,)+tuple(O[(j+i)%len(O)] for i in range(len(O)-len(P)+2))
    if col is not None:
        N=neighbors(out)
        assert len(N)==n and all(len({col[u] for u in ns})>=min(3,len(ns)) for ns in N)
    return out,outer

def independent_zero(F,O,P,marks,word):
    faces,outer=assembled(F,O,P,marks)
    plane(faces,outer)
    N=neighbors(faces); n=len(N)
    with Solver(name='g3') as S:
        for v,ns in enumerate(N):
            X=[1+4*v+c for c in range(4)]
            S.add_clause(X)
            for x,y in combinations(X,2): S.add_clause([-x,-y])
            Y=[x+4*n for x in X]
            for c,y in enumerate(Y):
                xs=[1+4*u+c for u in ns]
                S.add_clause([-y]+xs)
                for x in xs: S.add_clause([-x,y])
            for yy in combinations(Y,5-min(3,len(ns))): S.add_clause(list(yy))
        sat=S.solve()
    print("CANDIDATE",word,"path",P,"marks",sorted(marks),
          "bounded_faces",faces,"outer",outer,"full_SAT",sat,flush=True)
    assert not sat
    raise SystemExit

def tested(word,stats):
    F,O=disk(word)
    plane(F,O)
    N=neighbors(F); n=len(N); f=len(F); b=len(O)
    x=lambda v,c: 1+4*v+c
    M=[1+4*n+j for j in range(f)]
    free=[1+4*n+f+v for v in range(n)]
    strict=1+5*n+f
    pe=[strict+1+j for j in range(b)]
    inc=[[] for _ in N]
    C=[]
    for v in range(n):
        X=[x(v,c) for c in range(4)]
        C.append(X)
        C.extend([-a,-d] for a,d in combinations(X,2))
    for j,t in enumerate(F):
        for v in t: inc[v].append(j)
        for a,d in combinations(t,2):
            C.extend([-M[j],-x(a,c),-x(d,c)] for c in range(4))
    for v,ns in enumerate(N):
        for colors in combinations(range(4),min(3,len(ns))-1):
            z=[free[v]]+[x(u,c) for u in ns for c in range(4) if c not in colors]
            C.extend([z+[M[j] for j in inc[v]],z+[-strict]])
        C.append([-free[v],-x(v,3)])
    for i,a in enumerate(O):
        d=O[(i+1)%b]
        C.extend([-pe[i],-x(a,c),-x(d,c)] for c in range(3))

    # Orbit reduction for this ring word uses only its actual stabilizer.
    autos=[]
    for j in range(len(word)):
        if all(word[i]==word[(j+i)%len(word)] for i in range(len(word))):
            autos.append((2*j,1))
        if all(word[i]==(word[(j-1-i)%len(word)]^1) for i in range(len(word))):
            autos.append((2*j,-1))
    paths=[]; used=set()
    for L in sorted(range(2,b+1),key=lambda l:not 4<=l<=b-2):
        for s in range(b):
            q=tuple((s+i)%b for i in range(L))
            if min(q,q[::-1]) in used: continue
            for j,d in autos:
                r=tuple((j+d*i)%b for i in q)
                used.add(min(r,r[::-1]))
            paths.append(q)

    def decode(S):
        model=set(S.get_model())
        return [next(c for c in range(4) if x(v,c) in model) for v in range(n)]

    with Solver(name='m22',bootstrap_with=C) as S:
        # A proper coloring with the whole rim avoiding 3 and with every
        # original neighborhood satisfied covers every path and marking.
        if S.solve(assumptions=[-a for a in free]+[strict]+M+[-x(v,3) for v in O]):
            A=decode(S)
            assert all(len({A[u] for u in t})==3 for t in F)
            assert all(len({A[u] for u in ns})>=min(3,len(ns)) for ns in N)
            assert all(A[v]!=3 for v in O)
            stats['whole_rim_witnesses']+=1
            stats['paths']+=len(paths); stats['cases']+=len(paths)*(1<<f)
            stats['cores']+=1
            return
        for q in paths:
            P=tuple(O[i] for i in q)
            off=[v for v in range(n) if v not in P]
            fixed=[free[v] if v in P else -free[v] for v in range(n)]
            fixed += [pe[i] for i in q[:-1]]+[x(P[0],0),x(P[1],1)]
            if S.solve(assumptions=fixed+[strict]+M):
                A=decode(S)
                assembled(F,O,P,set(),A)
                assembled(F,O,P,set(range(f)),A)
                stats['path_universal']+=1
            else:
                # A witness covers a marking iff all its nonrainbow faces
                # are unmarked and every deficient off-path vertex touches
                # a mark. Search symbolically for a mask not yet covered.
                with Solver(name='g3') as master:
                    for v in off:
                        for j in inc[v]:
                            master.add_clause([-(1+f+v),-(1+j)])
                    k=0
                    while master.solve():
                        if monotonic()-start>215:
                            print("Time stop within",word,"path",P,"witnesses so far",k,
                                  "completed work this row",dict(stats),flush=True)
                            raise SystemExit
                        model=set(master.get_model())
                        marks={j for j in range(f) if 1+j in model}
                        if not S.solve(assumptions=fixed+[-strict]+[
                                y if j in marks else -y for j,y in enumerate(M)]):
                            independent_zero(F,O,P,marks,word)
                        A=decode(S)
                        assembled(F,O,P,marks,A)
                        bad=[1+j for j,t in enumerate(F) if len({A[u] for u in t})<3]
                        deficient=[1+f+v for v in off
                                   if len({A[u] for u in N[v]})<min(3,len(N[v]))]
                        master.add_clause(bad+deficient)
                        k+=1
                stats['multi_paths']+=1
                stats['multi_witnesses']+=k
                stats['max_per_path']=max(k,stats['max_per_path'])
            stats['paths']+=1; stats['cases']+=1<<f
        stats['cores']+=1

for k in range(3,9):
    stats=Counter(); covered=set()
    for word in product(range(4),repeat=k):
        if word in covered: continue
        covered.update(orbit(word))
        tested(word,stats)
        if monotonic()-start>215:
            print("Time stop after completed ring",word,"row partial",dict(stats),flush=True)
            raise SystemExit
    assert len(covered)==4**k
    print("ring size",k,"ordered words",len(covered),dict(stats),
          "elapsed",round(monotonic()-start,2),flush=True)
```
