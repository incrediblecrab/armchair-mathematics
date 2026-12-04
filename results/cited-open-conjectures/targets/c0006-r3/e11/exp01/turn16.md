```python
from itertools import combinations
from functools import cmp_to_key
from time import monotonic
import numpy as np
from pysat.solvers import Solver

def probe(s, h, M, seconds):
    # Mark the first h and last s-h copies of each core type. In a lift,
    # m=t-s other copies lie in the open interval between its two guards.
    # Choose 2s+2 marked vertices AND all m extra copies of two blue core
    # types. Test this single vertex set for every interleaving and m>=M.
    start = monotonic()
    core = (0,1,3,4,6)
    w = [a for a in range(8) for _ in range(s if a in core else 1)]
    n, k = len(w), 2*s+2
    J = [[i for i in range(n) if w[i]==a] for a in range(8)]
    def blue(a,b): return (a-b)%8 in (0,1,2,6,7)
    red = np.array([[not blue(a,b) for b in range(8)] for a in range(8)])
    sets = np.array(list(combinations(range(n),k)),dtype=np.int16)
    ij = list(combinations(range(k),2))
    ii,jj = np.array(ij).T
    slot = np.arange(k)
    with Solver(name='cadical195') as S:
        nv = 0
        lt = [[0]*n for _ in w]
        for x,y in combinations(range(n),2):
            nv+=1
            lt[x][y],lt[y][x]=nv,-nv
            if w[x]==w[y]: S.add_clause([nv])
        for x,y,z in combinations(range(n),3):
            S.add_clause([-lt[x][y],-lt[y][z],lt[x][z]])
            S.add_clause([lt[x][y],lt[y][z],-lt[x][z]])
        S.add_clause([lt[J[5][0]][J[7][0]]])
        learned=set()
        models=0
        def separated(lo,ls,hi,hs):
            # Zero-based ranks of AP-neighbours on K=k+2m vertices sum
            # to K-1 or K. These inequalities exclude both sums.
            return (((hs<=2)&(hi+(hs-2)*M<k-1)) |
                    ((ls>=2)&(lo+(ls-2)*M>k)))
        while monotonic()-start<seconds:
            S.conf_budget(1800)
            res=S.solve_limited()
            if res is None: continue
            if not res:
                print("ALL ORDERS EXCLUDED",s,h,"t >=",s+M,
                      "models",models,"clauses",len(learned),flush=True)
                return True
            models+=1
            model=set(S.get_model())
            order=sorted(range(n),key=cmp_to_key(lambda x,y: 0 if x==y else
                         -1 if lt[x][y] in model else 1))
            a=np.array([w[x] for x in order])
            gap={c:tuple(np.where(a==c)[0][h-1:h+1]) for c in core}
            before=len(learned)
            def block(pos):
                v=[order[i] for i in sorted(set(pos))]
                key=tuple(sorted(-lt[x][y] for x,y in zip(v,v[1:]) if w[x]!=w[y]))
                if key not in learned:
                    learned.add(key)
                    S.add_clause(list(key))
            for u,v in combinations(core,2):
                if not blue(u,v): continue
                gu,Gu=gap[u]
                gv,Gv=gap[v]
                guards=[gu,Gu,gv,Gv]
                p=np.arange(n)
                l=(Gu<=p).astype(int)+(Gv<=p)
                r=(gu<p).astype(int)+(gv<p)
                # For marked pair at slots i,j extrema of its rank sum
                # result from moving all other copies late/early.
                # Cache valid slot/position combinations, then DFS to
                # reject subsets without materializing every pair test.
                good={}
                for i,j in ij:
                    good[i,j]=(~red[a[:,None],a[None,:]] |
                               separated(i+j,l[:,None]+l[None,:],
                                         i+j,r[:,None]+r[None,:]))
                for batch in range(0,len(sets),16384):
                    T=sets[batch:batch+16384]
                    ok=np.ones(len(T),dtype=bool)
                    for i,j in ij:
                        ok &= good[i,j][T[:,i],T[:,j]]
                    T=T[ok]
                    if not len(T): continue
                    ok=np.ones(len(T),dtype=bool)
                    for c,g,G,b,B in ((u,gu,Gu,gv,Gv),(v,gv,Gv,gu,Gu)):
                        # For pair (marked x, extra e of type c), rank
                        # sum = 1 + sum_{z!=x,e} ([z<x]+[z<e]).
                        # Minimize by moving e early, all others late;
                        # maximize with e late, all others early. The
                        # comparison of x with e cancels out identically.
                        lowown=(G<=T).astype(int)
                        highown=1+(g<T).astype(int)
                        low=1+slot+(T<=g).sum(axis=1)[:,None]-(T<=g)-lowown
                        high=1+slot+(T<G).sum(axis=1)[:,None]-(T<G)-highown
                        ls=lowown+(B<=T)+int(B<=g)
                        hs=highown+(b<T)+int(b<G)
                        ok &= ((~red[c,a[T]])|separated(low,ls,high,hs)).all(axis=1)
                    hits=T[ok]
                    if len(hits):
                        for row in hits[::max(1,len(hits)//24)]:
                            block(guards+row.tolist())
                            # Directly check early, late and interspersed
                            # placements at two multiplicities.
                            for m in {M,M+2}:
                                for style in range(3):
                                    sel=[(float(i),int(a[i])) for i in row]
                                    for c,g,G in ((u,gu,Gu),(v,gv,Gv)):
                                        for d in range(m):
                                            f=(d+1)/(m+1)
                                            pos=(g+.2*f if style==0 else G-.2*f if style==1
                                                 else g+(G-g)*f)
                                            sel.append((pos,c))
                                    A=[b for _,b in sorted(sel)]
                                    K=len(A)
                                    pth=[i//2 if i%2==0 else K-1-i//2 for i in range(K)]
                                    assert all(blue(A[i],A[j]) for i,j in zip(pth,pth[1:]))
            if len(learned)==before:
                print("unblocked profile",s,h,"t >=",s+M,''.join(map(str,a)),
                      "models",models,"clauses",len(learned),flush=True)
                return False
        print("budget",s,h,M,"models",models,"clauses",len(learned),flush=True)
        return False

for cfg in [(2,1,1,30),(2,1,15,40),(3,1,14,65),(3,2,14,65),(3,1,1,50)]:
    if probe(*cfg): break
```
