```python
from itertools import combinations
from functools import cmp_to_key
from time import monotonic
from pysat.solvers import Solver

# Allow arbitrary interleavings within BOTH two-letter blocks of the seed,
# with no restrictions on where the three singletons occur. A projected
# path certificate excludes all t >= s+1, not just its particular profile.
def probe(s, reverse, budget):
    start = monotonic()
    h = s//2
    core = (0,1,3,4,6)
    w = [a for a in range(8) for _ in range(s if a in core else 1)]
    n, target = len(w), 2*s+2
    J = [[i for i in range(n) if w[i]==a] for a in range(8)]
    def blue(a,b): return (a-b)%8 in (0,1,2,6,7)
    Cs = [set((a+d)%8 for d in range(3)) for a in range(8)]
    Cs = [C for C in Cs if len(C.intersection(core))==2]
    band = {0:0,1:0,3:1,4:2,6:2}
    with Solver(name='cadical195') as S:
        lt = [[0]*n for _ in w]
        nv = 0
        for x,y in combinations(range(n),2):
            nv += 1
            lt[x][y],lt[y][x] = nv,-nv
            if w[x]==w[y]:
                S.add_clause([nv])
            elif w[x] in band and w[y] in band and band[w[x]]!=band[w[y]]:
                S.add_clause([nv if (band[w[x]]<band[w[y]]) != reverse else -nv])
        for x,y,z in combinations(range(n),3):
            S.add_clause([-lt[x][y],-lt[y][z],lt[x][z]])
            S.add_clause([lt[x][y],lt[y][z],-lt[x][z]])
        counts = [0,0,0]
        learned = set()
        models = 0
        while monotonic()-start < budget:
            S.conf_budget(1800)
            res = S.solve_limited()
            if res is None: continue
            if not res:
                print("ALL BLOCK INTERLEAVINGS EXCLUDED for t >=",s+1,
                      "reverse",reverse,"models",models,"blocks",counts,flush=True)
                return True
            models += 1
            model = set(S.get_model())
            order = sorted(range(n),key=cmp_to_key(lambda x,y: 0 if x==y else
                           -1 if lt[x][y] in model else 1))
            a = [w[x] for x in order]
            ix = [[i for i in range(n) if a[i]==b] for b in range(8)]
            gap = {b:(ix[b][h-1],ix[b][h]) for b in core}
            before = len(learned)
            def block(k,rel):
                assert all(x<=y for x,y in rel)
                key = tuple(sorted({-lt[order[x]][order[y]] for x,y in rel
                                    if x>=0 and y<n and x!=y and a[x]!=a[y]}))
                if key not in learned:
                    learned.add(key)
                    S.add_clause(list(key))
                    counts[k] += 1
            def chain(p):
                p=sorted(p)
                return list(zip(p,p[1:]))
            def cuts(p,C):
                r=[]
                for b in C:
                    u=[j for j in ix[b] if j<p]
                    v=[j for j in ix[b] if j>p]
                    if u: r.append((u[-1],p))
                    if v: r.append((p,v[0]))
                return r

            # For P={0,1} or {3,4} and its two neighbouring singletons,
            # their mutual red edge must be an AP edge on these 2t+2
            # vertices. Difference (#P left of both)-(#P right of both)
            # must be 0 or 1.
            for c,d,b,e in ((0,1,2,7),(3,4,2,5)):
                x,y=sorted((ix[b][0],ix[e][0]))
                delta=sum((i<x)-(i>y) for z in (c,d) for i in ix[z])
                lo=hi=0
                for z in (c,d):
                    g,G=gap[z]
                    lo += 1 if G<=x else -1 if G>y else 0
                    hi += -1 if g>=y else 1 if g<x else 0
                if (lo>=0 and delta+lo>1) or (hi<=0 and delta+hi<0):
                    block(0,[(x,y)]+cuts(x,(c,d))+cuts(y,(c,d)))

            # Best exterior path for each pair of boundary vertices and
            # orientation. Check its order directly before using it.
            states=[(-1,n,())]
            bestR=[() for _ in a]
            for i in range(n):
                bestL=(i,)
                states.append((i,n,bestL))
                for j in range(n-1,i,-1):
                    if not blue(a[i],a[j]): continue
                    pr=bestL+(j,)
                    pl=bestR[j]+(i,) if bestR[j] else ()
                    states.append((i,j,pr))
                    if pl: states.append((i,j,pl))
                    if len(pl)>len(bestL): bestL=pl
                    if len(pr)>len(bestR[j]): bestR[j]=pr
            for i,j,p in states:
                assert all(blue(a[x],a[y]) for x,y in zip(p,p[1:]))
                assert list(p[::2])==sorted(p[::2]) and list(p[1::2])==sorted(p[1::2],reverse=True)
                assert not p[1::2] or max(p[::2])<min(p[1::2])

            for C in Cs:
                A,B=sorted(C.intersection(core))
                g=min(gap[A][0],gap[B][0])
                G=max(gap[A][1],gap[B][1])
                for i,j,p in states:
                    if i>g or j<G or (p and a[p[-1]] not in C): continue
                    interior=[x for x in range(i+1,j) if a[x] in C]
                    if len(p)+len(interior)<target: continue
                    rel=chain(p)+[(i,gap[b][0]) for b in (A,B)]+[(gap[b][1],j) for b in (A,B)]
                    for b in C:
                        z=[x for x in interior if a[x]==b]
                        if z: rel.extend(((i,z[0]),(z[-1],j)))
                    block(1,rel)

            L=[[()]*n for _ in a]
            R=[[()]*n for _ in a]
            for i in reversed(range(n)):
                L[i][i]=R[i][i]=(i,)
                for j in range(i+1,n):
                    l,r=L[i][j-1],R[i+1][j]
                    if blue(a[i],a[j]):
                        if 1+len(R[i+1][j])>len(l): l=(i,)+R[i+1][j]
                        if 1+len(L[i][j-1])>len(r): r=(j,)+L[i][j-1]
                    L[i][j],R[i][j]=l,r
            for b in core:
                for c in core:
                    g,G=gap[b]
                    u,U=gap[c]
                    if G>=u or not blue(b,c): continue
                    tails=[
                        max([()]+[L[z][u] for z in range(G,u+1) if blue(c,a[z])],key=len),
                        max([()]+[R[G][z] for z in range(G,u+1) if blue(b,a[z])],key=len)]
                    for i,j,p in states:
                        odd=len(p)%2
                        if i>g or j<U or (p and not blue(a[p[-1]],c if odd else b)): continue
                        q=tails[odd]
                        if len(p)+len(q)<target: continue
                        rel=chain(p)+chain(q)+[(i,g),(U,j),(G,u)]
                        if q: rel+= [(G,min(q)),(max(q),u)]
                        block(2,rel)

            if len(learned)==before:
                print("unresolved profile",s,reverse,''.join(map(str,a)),
                      "models",models,"blocks",counts,flush=True)
                return False
        print("budget",s,reverse,"models",models,"blocks",counts,flush=True)
        return False

for rev in (False,True):
    for s,b in ((2,15),(3,18),(4,30),(6,55)):
        if probe(s,rev,b): break
```
