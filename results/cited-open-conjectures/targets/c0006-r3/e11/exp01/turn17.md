```python
from itertools import combinations
from functools import cmp_to_key
from time import monotonic
from pysat.solvers import Solver

# Measure which core spans must overlap in any unrestricted survivor.
# A|B only requires last(a)<first(b) for a in A, b in B; all other
# core types, as well as all three singletons, remain unrestricted.
def span_test(s,h,seconds):
    start=monotonic()
    core=(0,1,3,4,6)
    w=[a for a in range(8) for _ in range(s if a in core else 1)]
    n=len(w)
    J=[[i for i in range(n) if w[i]==a] for a in range(8)]
    def blue(a,b): return (a-b)%8 in (0,1,2,6,7)
    Cs=[{(a+d)%8 for d in range(3)} for a in range(8)]
    Cs=[C for C in Cs if len(C.intersection(core))==2]
    targets=[]
    for total in (2,3,4):
        for k in range(1,total):
            for A in combinations(core,k):
                for B in combinations([a for a in core if a not in A],total-k):
                    refl=lambda C:tuple(sorted((4-a)%8 for a in C))
                    if (A,B)<=(refl(A),refl(B)): targets.append((A,B))
    def fmt(Q): return [''.join(map(str,A))+'|'+''.join(map(str,B)) for A,B in Q]
    with Solver(name='cadical195') as S:
        nv=0
        lt=[[0]*n for _ in w]
        for x,y in combinations(range(n),2):
            nv+=1
            lt[x][y],lt[y][x]=nv,-nv
            if w[x]==w[y]: S.add_clause([nv])
        for x,y,z in combinations(range(n),3):
            S.add_clause([-lt[x][y],-lt[y][z],lt[x][z]])
            S.add_clause([lt[x][y],lt[y][z],-lt[x][z]])
        learned=set()
        excluded=[]
        unblocked=[]
        models=0
        for A,B in targets:
            if any(set(P)<=set(A) and set(Q)<=set(B) for P,Q in excluded): continue
            ass=[lt[J[a][-1]][J[b][0]] for a in A for b in B]
            if any(all(u in m for u in ass) for m in unblocked): continue
            while monotonic()-start<seconds:
                S.conf_budget(1800)
                res=S.solve_limited(assumptions=ass)
                if res is None: continue
                if not res:
                    excluded.append((A,B))
                    P,Q=refl(A),refl(B)
                    if (P,Q)!=(A,B): excluded.append((P,Q))
                    break
                models+=1
                model=set(S.get_model())
                order=sorted(range(n),key=cmp_to_key(lambda x,y: 0 if x==y else
                             -1 if lt[x][y] in model else 1))
                a=[w[x] for x in order]
                ix=[[i for i in range(n) if a[i]==b] for b in range(8)]
                gap={b:(ix[b][h-1],ix[b][h]) for b in core}
                before=len(learned)
                def block(rel):
                    assert all(i<=j for i,j in rel)
                    c=tuple(sorted({-lt[order[i]][order[j]] for i,j in rel
                                    if i>=0 and j<n and i!=j and a[i]!=a[j]}))
                    if c not in learned:
                        learned.add(c)
                        S.add_clause(list(c))
                def chain(p):
                    v=sorted(p)
                    return list(zip(v,v[1:]))
                def cuts(p,C):
                    r=[]
                    for b in C:
                        u=[j for j in ix[b] if j<p]
                        v=[j for j in ix[b] if j>p]
                        if u: r.append((u[-1],p))
                        if v: r.append((p,v[0]))
                    return r
                for c,d,b,e in ((0,1,2,7),(3,4,2,5)):
                    x,y=sorted((ix[b][0],ix[e][0]))
                    delta=sum((i<x)-(i>y) for z in (c,d) for i in ix[z])
                    lo=hi=0
                    for z in (c,d):
                        g,G=gap[z]
                        lo+=1 if G<=x else -1 if G>y else 0
                        hi+=-1 if g>=y else 1 if g<x else 0
                    if (lo>=0 and delta+lo>1) or (hi<=0 and delta+hi<0):
                        block([(x,y)]+cuts(x,(c,d))+cuts(y,(c,d)))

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
                target=2*s+2
                for C in Cs:
                    ab=C.intersection(core)
                    g=min(gap[b][0] for b in ab)
                    G=max(gap[b][1] for b in ab)
                    for i,j,p in states:
                        if i>g or j<G: continue
                        if not p or a[p[-1]] in C:
                            I,K=i,j
                            rel=[]
                        elif len(p)%2==0:
                            z=next((k for k in range(i+1,min(g,j-1)+1)
                                    if a[k] in C and blue(a[p[-1]],a[k])),None)
                            if z is None: continue
                            I,K=z,j
                            rel=[(i,z),(z,j)]
                        else:
                            z=next((k for k in range(j-1,max(i+1,G)-1,-1)
                                    if a[k] in C and blue(a[p[-1]],a[k])),None)
                            if z is None: continue
                            I,K=i,z
                            rel=[(i,z),(z,j)]
                        interior=[k for k in range(I+1,K) if a[k] in C]
                        if len(p)+len(interior)+bool(rel)<target: continue
                        rel+=chain(p)+[(I,gap[b][0]) for b in ab]+[(gap[b][1],K) for b in ab]
                        for b in C:
                            v=[k for k in interior if a[k]==b]
                            if v: rel.extend(((I,v[0]),(v[-1],K)))
                        block(rel)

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
                            tail=tails[odd]
                            if len(p)+len(tail)<target: continue
                            rel=chain(p)+chain(tail)+[(i,g),(U,j),(G,u)]
                            if tail: rel.extend(((G,min(tail)),(max(tail),u)))
                            block(rel)
                if len(learned)==before:
                    unblocked.append(model)
                    break
            else:
                print("budget during",fmt([(A,B)]),flush=True)
                break
        for total in (2,3,4):
            group=[(A,B) for A,B in targets if len(A)+len(B)==total]
            yes=[(A,B) for A,B in group if any(set(P)<=set(A) and set(Q)<=set(B)
                                                for P,Q in excluded)]
            mins=[z for z in yes if z in excluded]
            print("s,h",s,h,"t >=",s+1,"total types",total,"excluded up to reflection",
                  len(yes),"/",len(group),"minimal new exclusions",fmt(mins),flush=True)
        print("models",models,"universal path clauses",len(learned),
              "seconds",round(monotonic()-start,1),flush=True)

for s,h,b in [(2,1,30),(4,2,100),(6,3,120)]:
    span_test(s,h,b)
```
