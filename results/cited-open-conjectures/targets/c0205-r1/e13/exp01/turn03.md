```python
from itertools import combinations
from hashlib import sha256
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

# Audit the same three slices without fragment disjointness, a forest
# constraint, or any classification of mixed cuts or interface allocations.
V = tuple(range(15))
X, Y = V[:7], V[7:]
I = {(0,7), (0,8), (1,9), (2,10)}
H = [(u,v) for u in Y for v in X]

def formula(a):
    p, F = IDPool(), []
    def card(seq, n, how="equals"):
        F.extend(getattr(CardEnc, how)(lits=list(seq), bound=n, vpool=p).clauses)
    A = {(i,j):p.id() for i in V for j in V if i != j
         and (i not in X or j not in Y or (i,j) in I)}
    F.extend([A[e]] for e in sorted(I))
    exc = [p.id() for _ in X]
    card(exc,1)
    for i in V:
        card([z for (u,v),z in A.items() if u==i], 3 if i in X else 4)
        col = [z for (u,v),z in A.items() if v==i]
        if i in X:
            card(col + [-exc[i]],5)
        else:
            card(col,3)

    # Deleting any two vertices cannot isolate a nonempty X subset
    # in the outgoing direction or a nonempty Y subset in the incoming one.
    for P in (X,Y):
        for size in range(1,len(P)+1):
            for U in combinations(P,size):
                B = sorted(set(P)-set(U))
                J = ({v for u,v in I if u in U} if P==X
                     else {u for u,v in I if v in U})
                if len(J) <= 2:
                    for T in combinations(B,min(len(B),2-len(J))):
                        F.append([A[i,j] if P==X else A[j,i]
                                  for i in U for j in B if j not in T])

    def cut(on=None):
        L,S,R = [[p.id() for _ in V] for side in range(3)]
        for t in zip(L,S,R):
            F.append(([] if on is None else [-on]) + list(t))
            F.extend([-i,-j] for i,j in combinations(t,2))
            if on is not None:
                F.extend([-i,on] for i in t)
        return L,S,R

    L,S,R = cut()
    card(S[:7],a)
    card(S[7:],2-a)
    F.extend([L[:7], R[7:]])
    plant = {e:p.id() for e in H}
    card(plant.values(),1)
    for (i,j),z in A.items():
        c = [-L[i],-R[j],-z]
        if (i,j) in plant:
            w = plant[i,j]
            c.append(w)
            F.extend([[-w,L[i]],[-w,R[j]],[-w,z]])
        F.append(c)

    # Lex-maximal representative under interface-preserving transpositions.
    groups = [((i,j),) for G in (X[3:],Y[4:],Y[:2]) for i,j in combinations(G,2)]
    groups.append(((1,2),(9,10)))
    for swaps in groups:
        pi=list(V)
        for i,j in swaps:
            pi[i],pi[j]=pi[j],pi[i]
        pairs=[(row[i],row[pi[i]]) for row in (L,S) for i in V]
        for tab in (plant,{e:A[e] for e in H},A):
            pairs.extend((b,tab[pi[i],pi[j]]) for (i,j),b in tab.items())
        prev=None
        seen=set()
        for x,y in pairs:
            key=tuple(sorted((x,y)))
            if x==y or key in seen:
                continue
            seen.add(key)
            pre=[] if prev is None else [-prev]
            F.append(pre+[x,-y])
            prev=p.id()
            F.extend([pre+[x,y,prev],pre+[-x,-y,prev]])

    if a==1:
        for u,v in H:
            on=A[u,v]
            l,s,r=cut(on)
            card(s,2,"atmost")
            F.extend([[-on,l[u]],[-on,r[v]]])
            for (i,j),z in A.items():
                if (i,j)!=(u,v):
                    F.append([-l[i],-r[j],-z])
    return p.top,F

for a in (2,0,1):
    top,F=formula(a)
    digest=sha256()
    for c in F:
        digest.update((" ".join(map(str,c))+" 0\n").encode())
    with Glucose4(bootstrap_with=F,with_proof=True) as g:
        ans=None
        end=monotonic()+(140 if a==1 else 8)
        while ans is None and monotonic()<end and g.accum_stats()["conflicts"]<240000:
            g.conf_budget(3000)
            ans=g.solve_limited()
        print("a",a,"variables",top,"clauses",len(F),"CNF",digest.hexdigest(),
              "result",ans,"conflicts",g.accum_stats()["conflicts"],flush=True)
        proof=(g.get_proof() or []) if ans is False else []
    if ans is False:
        n=0
        pd=sha256()
        with Minisat22(bootstrap_with=F) as ck:
            for line in proof:
                pd.update((line+"\n").encode())
                if line.startswith("d"):
                    continue
                c=list(map(int,line.split()))
                assert c.pop()==0
                assert not ck.propagate(assumptions=[-i for i in c])[0]
                ck.add_clause(c)
                n+=1
            assert not ck.propagate()[0]
        print("verified RUP additions",n,"proof",pd.hexdigest(),flush=True)
```
