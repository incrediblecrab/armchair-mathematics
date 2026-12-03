```python
from itertools import combinations, product, permutations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Check the missing ordering step: in a minimum-cycle factor draw P -> Q
# only if an uncharged forward arc exists. Pairs without an arrow can
# be ordered either way. A strict directed cycle need not be a triangle.
def strict_cycle(L, deadline):
    n=sum(L); k=len(L); V=IDPool(); C=[]
    arcs={}; su={}; parts=[]
    for p in L:
        st=len(su); P=list(range(st,st+p)); parts.append(P)
        su.update(zip(P,P[1:]+P[:1]))
    col=[[V.id(('c',i,a)) for a in range(5)] for i in range(n)]
    for i,ci in enumerate(col):
        C.append(ci)
        C.extend([-a,-b] for a,b in combinations(ci,2))
        for a in range(1,5):
            C.append([-ci[a]]+[col[j][a-1] for j in range(i)])
    for a in range(5):
        C+=CardEnc.atmost([ci[a] for ci in col],3,vpool=V,encoding=EncType.seqcounter).clauses
    for i,j in combinations(range(n),2):
        a,b=V.id(('e',i,j)),V.id(('e',j,i))
        arcs[i,j]=a; arcs[j,i]=b
        C.append([-a,-b])
        for h in range(5):
            C.extend([[-col[i][h],-col[j][h],-a],[-col[i][h],-col[j][h],-b],
                      [-col[i][h],col[j][h],a,b]])
    for i in range(n): C.append([arcs[i,su[i]]])
    def jump(i,j): return arcs[i,su[j]]
    for P,Q in combinations(parts,2):
        for i,j in product(P,Q): C.append([-jump(i,j),-jump(j,i)])
        for i,h in combinations(P,2):
            for j,l in combinations(Q,2):
                C.append([-jump(j,i),-jump(l,h),-jump(i,l),-jump(h,j)])
                C.append([-jump(i,j),-jump(h,l),-jump(l,i),-jump(j,h)])
    for e,P in enumerate(parts):
        # Normalize the tail-index of each strict witness using its own
        # cycle rotation; the head-index is left free.
        i=P[0]; opts=[]
        for j in parts[(e+1)%k]:
            b=V.id(('w',e,j))
            C.extend([[-b,jump(i,j)],[-b,arcs[su[i],j]]])
            opts.append(b)
        C.append(opts)
    # Any one-cut-per-cycle splice along any cycle of parts merges them.
    for t in range(3,k+1):
        for T in combinations(range(k),t):
            for order in permutations(T[1:]):
                I=(T[0],)+order
                for cut in product(*(parts[h] for h in I)):
                    C.append([-jump(cut[j-1],cut[j]) for j in range(t)])
    cuts=Counter()
    with Solver(name='g4',bootstrap_with=C) as sol:
        while monotonic()<deadline:
            sol.conf_budget(30000)
            sat=sol.solve_limited()
            if sat is None: continue
            if not sat: return 'UNSAT',dict(cuts)
            mod=set(sol.get_model())
            out=[sum(1<<j for j in range(n) if i!=j and arcs[i,j] in mod) for i in range(n)]
            @lru_cache(None)
            def path(v,rem,root):
                if not rem: return () if out[v]>>root&1 else None
                cand=out[v]&rem
                while cand:
                    bit=cand&-cand; cand-=bit
                    j=bit.bit_length()-1
                    h=path(j,rem^bit,root)
                    if h is not None: return (j,)+h
                return None
            @lru_cache(None)
            def cover(mask,num):
                if mask.bit_count()<3*num: return None
                bit=mask&-mask; root=bit.bit_length()-1
                rem=mask^bit
                sub=rem
                while sub:
                    if sub.bit_count()>=2 and (num==1 or (rem^sub).bit_count()>=3*(num-1)):
                        h=path(root,sub,root)
                        if h is not None:
                            rest=() if num==1 else cover(rem^sub,num-1)
                            if rest is not None: return ((root,)+h,)+rest
                    if num==1: break
                    sub=(sub-1)&rem
                return None
            for t in range(1,k):
                cycles=cover((1<<n)-1,t)
                if cycles is not None: break
            if cycles is None:
                return 'strict cycle possible in minimum factor',out,tuple(next(
                    a for a in range(5) if col[i][a] in mod) for i in range(n))
            assert sorted(i for h in cycles for i in h)==list(range(n))
            sol.add_clause([-arcs[h[j-1],h[j]] for h in cycles for j in range(len(h))])
            cuts[t]+=1
        return 'timeout',dict(cuts)

def seq(n,k):
    if k==1:
        if n>=3: yield (n,)
    else:
        for i in range(3,n-3*(k-1)+1):
            for tail in seq(n-i,k-1): yield (i,)+tail
def canon(L):
    return min(a[j:]+a[:j] for a in (L,L[::-1]) for j in range(len(L)))
start=monotonic()
for k in (3,4,5):
    for n in list(range(3*k,13))+[15]:
        for L in sorted({canon(L) for L in seq(n,k)}):
            if monotonic()-start>238: break
            print("strict",L,strict_cycle(L,min(start+250,monotonic()+15)),flush=True)
```\n
