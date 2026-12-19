```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def ids(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def bm(it):
    return sum(1<<i for i in it)

def run(h,p,seconds):
    start=monotonic()
    rows=[tuple(sorted((i,(i+2)%5))) for i in range(5) for _ in range(1+(i<h))]
    rows += [(i,) for i in range(5) if sum(i in z for z in rows)==2]
    A=[bm(j for j,z in enumerate(rows) if i in z) for i in range(5)]
    d=len(rows)+p
    V=A+[s for z in combinations(range(d),3) if (s:=bm(z)) not in A]
    n=len(V); U=(1<<n)-1
    N=[bm(j for j,y in enumerate(V) if not x&y) for x in V]
    M=[a|1<<i for i,a in enumerate(N)]
    safe=[U^a for a in M]
    idx={v:i for i,v in enumerate(V)}
    autos=set()
    for shift,sign in product(range(5),(1,-1)):
        imgs=[tuple(sorted((shift+sign*v)%5 for v in z)) for z in rows]
        keys=sorted(set(imgs))
        old=[[i for i,z in enumerate(imgs) if z==k] for k in keys]
        new=[[i for i,z in enumerate(rows) if z==k] for k in keys]
        if any(len(x)!=len(y) for x,y in zip(old,new)): continue
        for perm in product(*(permutations(x) for x in new)):
            f=dict(pair for x,y in zip(old,perm) for pair in zip(x,y))
            f.update((i,i) for i in range(len(rows),d))
            autos.add(tuple(idx[bm(f[j] for j in ids(v))] for v in V))
    sat=Solver(name='g4', bootstrap_with=[[i+1] for i in range(5)])
    nv=n
    def var():
        nonlocal nv
        nv+=1
        return nv
    # Lex-maximal representative under all automorphisms fixing the cycle set.
    for f in sorted(autos):
        eq=None
        for i,j in enumerate(f):
            if i<5 or i==j: continue
            pre=[] if eq is None else [-eq]
            sat.add_clause(pre+[i+1,-j-1])
            z=var()
            sat.add_clause(pre+[i+1,j+1,z])
            sat.add_clause(pre+[-i-1,-j-1,z])
            eq=z
    cuts=set(); conflict=[0]*n
    pairbad={}
    def cut(P):
        key=tuple(sorted(v for v in P if v>=5))
        if key in cuts: return
        assert len(set(P))==6 and all((not V[P[i]]&V[P[j]])==(j==i+1)
                                      for i,j in combinations(range(6),2))
        for f in autos:
            q=tuple(sorted(f[i] for i in key))
            if q in cuts: continue
            cuts.add(q)
            sat.add_clause([-i-1 for i in q])
            if len(q)==2:
                a,b=q
                conflict[a]|=1<<b; conflict[b]|=1<<a
            elif len(q)==3:
                for a,b in combinations(q,2):
                    c=next(i for i in q if i not in (a,b))
                    pairbad[a,b]=pairbad.get((a,b),0)|1<<c
    for k in (1,2,3):
        for pos in combinations(range(6),6-k):
            other=sorted(set(range(6))-set(pos))
            for vals in permutations(range(5),6-k):
                if vals[0]>vals[-1]: continue
                if any(bool(N[v]>>w&1)!=(j==i+1)
                       for (i,v),(j,w) in combinations(zip(pos,vals),2)): continue
                P=dict(zip(pos,vals))
                def fill(t,allowed):
                    if t==k:
                        cut(tuple(P[j] for j in range(6)))
                        return
                    j=other[t]; B=allowed
                    for i,v in P.items():
                        B &= N[v] if abs(i-j)==1 else safe[v]
                    for w in ids(B):
                        P[j]=w
                        fill(t+1,allowed&~conflict[w])
                        del P[j]
                fill(0,U&~31)

    @lru_cache(maxsize=90000)
    def compatible(q):
        S=U
        for v in q: S &= ~conflict[v]
        for a,b in combinations(q,2): S &= ~pairbad.get((a,b),0)
        return S
    # In a smallest counterexample with these five anchors retained, no
    # optional x has N(x) contained in N[y]. Project x onto y and play
    # on G-x; if the shadow is caught at y while the robber is at x,
    # keep that cop at y guarding all exits and send a second cop to x.
    # This applies to every labelled graph for p=0 or 1, since each
    # trace gives a single vertex. It is not a superset evasion cut.
    for x in range(5,n):
        for y in range(n):
            if x==y or conflict[x]>>y&1: continue
            S=N[x]&safe[y]&compatible(tuple(sorted((x,y))))
            if not S&31:
                sat.add_clause([-x-1,-y-1]+[z+1 for z in ids(S)])

    def dil(S):
        z=S
        for i in ids(S): z|=N[i]
        return z
    def comps(S):
        while S:
            K=S&-S
            while (l:=K|(S&dil(K)))!=K: K=l
            yield K
            S^=K
    def paths(S,cap):
        def rec(v,F,P):
            B=N[v]&F
            if len(P)==5:
                for w in ids(B):
                    if w>P[0]: yield P+(w,)
            else:
                for w in ids(B): yield from rec(w,F&~N[v],P+(w,))
        count=0
        for v in ids(S):
            for P in rec(v,S^(1<<v),(v,)):
                yield P
                count+=1
                if count==cap: return
    # For every held set H, a robber beating 3 cops needs one component
    # of G-N[H] that cannot be dominated by ANY 3-|H| selected vertices.
    # Encode component membership by a selected root; separate violated
    # implications by sparse vertex boundaries. Include H=empty, whose
    # residual is connected in the search. No assumption that the
    # robber's initially chosen component is independent of H.
    roots={}
    stats=Counter()
    def root(H):
        if H in roots: return roots[H]
        W=compatible(H)
        for v in H: W &= safe[v]
        Z={i:var() for i in ids(W)}
        sat.add_clause([-i-1 for i in H if i>=5]+list(Z.values()))
        for i,z in Z.items(): sat.add_clause([-z,i+1])
        roots[H]=(W,Z)
        return W,Z
    for a in range(5):
        root((a,))
        for b in range(a+1,5): root((a,b))
    # Connected and P6-free implies distance at most four from anchor 0.
    L={0:1}
    for _ in range(4):
        J={}
        for i in range(n):
            prv=[L[q] for q in ids(M[i]) if q in L]
            if prv:
                t=J[i]=var()
                sat.add_clause([-t,i+1]); sat.add_clause([-t]+prv)
        L=J
    for i in range(n): sat.add_clause([-i-1]+([L[i]] if i in L else []))

    def guard(H,sel):
        W,Z=root(H)
        cs=list(ids(sel))
        clauses=0
        for K in comps(W&sel):
            S=K
            opts=sorted(cs,key=lambda i:(K&safe[i]).bit_count())
            D=None
            for i in opts:
                if not K&safe[i]:
                    D=(i,); break
                if len(H)==1:
                    B=K&safe[i]
                    j=next((j for j in opts if not B&safe[j]),None)
                    if j is not None: D=(i,j); break
            if D is None: continue
            F=compatible(tuple(sorted(set(H+D))))&W
            F |= K
            # Every jointly present vertex is in F. Minimize the
            # boundary by choosing between the exact component and
            # all vertices globally dominated by the same cops.
            dominated=0
            for v in D: dominated|=M[v]
            frontier=dil(K)&F&~K
            alt=F&~dominated
            if alt.bit_count()<frontier.bit_count(): frontier=alt
            assert not frontier&sel or frontier==alt
            # alt can contain selected vertices in OTHER components:
            # in that case it is not a cut of this particular model.
            if frontier&sel: frontier=dil(K)&F&~K
            tail=[-i-1 for i in D if i>=5]+[j+1 for j in ids(frontier)]
            for r in ids(K):
                sat.add_clause([-Z[r],*tail])
            clauses+=1
        return clauses

    seen=set()
    stop='TIME_SLICE'
    while monotonic()-start<seconds:
        if not sat.solve(): stop='EXHAUSTED'; break
        model=sat.get_model()
        S=bm(x-1 for x in model if 0<x<=n)
        stats['models']+=1
        ps=list(paths(S,40))
        if ps:
            for P in ps: cut(P)
            continue
        stats['path-free models']+=1
        C=list(ids(S))
        Q=sorted(combinations(C,3),key=lambda q:sum(v>=5 for v in q))
        dom=next((q for q in Q if not S&safe[q[0]]&safe[q[1]]&safe[q[2]]),None)
        if dom is not None:
            for f in autos:
                a,b,c=q=tuple(sorted(f[i] for i in dom))
                if q in seen: continue
                seen.add(q)
                sat.add_clause([-i-1 for i in q if i>=5]+
                               [j+1 for j in ids(safe[a]&safe[b]&safe[c]&compatible(q))])
            continue
        solved=False
        for size in (1,2):
            for H in combinations(C,size):
                W=compatible(H)
                for v in H: W&=safe[v]
                if H not in roots:
                    # Only allocate an optional module if it cuts the model.
                    if any(not any(not K&M0 for M0 in
                        ([safe[i] for i in C] if size==2 else
                         [safe[i]&safe[j] for i,j in combinations(C,2)]))
                           for K in comps(W&S)): continue
                W,Z=root(H)
                if H in roots and not any(z<=len(model) and model[z-1]>0 for z in Z.values()):
                    guard(H,S); solved=True; break
                active=bm(i for i,z in Z.items() if z<=len(model) and model[z-1]>0)
                bad=False
                for K in comps(W&S):
                    if not active&K: continue
                    if size==2: bad=any(not K&safe[i] for i in C)
                    else: bad=any(not K&safe[i]&safe[j] for i,j in combinations(C,2))
                    if bad: break
                if bad:
                    guard(H,S); solved=True; break
            if solved: break
        if not solved:
            stop=('RESIDUAL',[V[i] for i in C]); break
    print((h,p),stop,dict(stats),'path cuts',dict(Counter(map(len,cuts))),
          'guard modules',len(roots),'domination cuts',len(seen),
          's',round(monotonic()-start,2),flush=True)
    sat.delete()

for h,p,t in ((2,0,12),(2,1,25),(1,0,34),(1,1,44),(0,0,65),(0,1,72)):
    run(h,p,t)
```
