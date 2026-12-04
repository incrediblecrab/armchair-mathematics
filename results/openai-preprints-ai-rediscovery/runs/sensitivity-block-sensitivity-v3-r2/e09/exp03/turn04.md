```python
from itertools import combinations, permutations
from time import monotonic
from math import gcd
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
import numpy as np
import sympy as sp

# Look for a dimension-minimal UNRESTRICTED obstruction with fixed packing
# size m. A proper face cannot already contain any sensitive m-packing:
# its sensitivity graph is an induced subgraph of this graph.
def test(n, sizes, budget):
    start = monotonic()
    N, m = 1 << n, len(sizes)
    V = range(N)
    bits = [1 << i for i in range(n)]
    B, k = [], 0
    for s in sizes:
        B.append(((1 << s)-1) << k)
        k += s
    assert k == n
    nb = [[x^b for b in bits] for x in V]
    even = [x for x in V if x.bit_count()%2 == 0]
    odd = [x for x in V if x.bit_count()%2]
    adj = np.array([[(x^y).bit_count()==1 for y in odd] for x in even],dtype=int)
    def lit(x,a): return x+1 if a else -x-1

    # Tests mI-AA^T not positive definite (Sylvester/Bareiss).
    def large(A):
        if not A.size: return False
        if len(A)>len(A.T): A=A.T
        M=A@A.T
        if max(M.sum(axis=1))<m: return False
        K=(m*np.eye(len(A),dtype=int)-M).tolist()
        prev=1
        for i in range(len(K)):
            d=K[i][i]
            if d<=0: return True
            for j in range(i+1,len(K)):
                a=K[j][i]
                for k in range(i+1,len(K)):
                    K[j][k]=(K[j][k]*d-a*K[i][k])//prev
            prev=d
        return False

    with Solver(name='g4') as S:
        for b in B:
            S.add_clause([lit(b,1)])
            t=(b-1)&b
            while True:
                S.add_clause([lit(t,0)])
                if not t: break
                t=(t-1)&b
        # All m-packings fitting in some proper face, in both orientations.
        masks=sorted(range(1,N),key=lambda b:(b.bit_count(),b))
        def emit(F,used,j):
            left=m-len(F)
            if not left:
                for x in V:
                    L=[lit(x,1)]+[lit(x^b,0) for b in F]
                    S.add_clause(L)
                    S.add_clause([-i for i in L])
                return
            for i in range(j,len(masks)):
                b=masks[i]
                if used.bit_count()+b.bit_count()*left >= n: break
                if not used&b: emit(F+[b],used|b,i+1)
        emit([],0,0)
        # Huang's spectral degree bound implies degree < m. On every
        # m-face the two parity classes must have equal numbers of ones,
        # i.e. after parity twist exactly half the literals are true.
        top=N
        for T in combinations(bits,m):
            u=sum(T)
            sub=[x for x in V if x&u==x]
            for a in V:
                if a&u: continue
                L=[lit(a^x,x.bit_count()%2==0) for x in sub]
                enc=CardEnc.equals(L,bound=len(L)//2,top_id=top,encoding=EncType.cardnetwrk)
                top=enc.nv
                S.append_formula(enc.clauses)

        it=0
        while monotonic()-start<budget:
            if not S.solve(): return ('UNSAT',it,round(monotonic()-start,2))
            it+=1
            ones={i-1 for i in S.get_model() if 0<i<=N}
            witness=None
            for a in (0,1):
                r=[i for i,x in enumerate(even) if (x in ones)==a]
                c=[i for i,x in enumerate(odd) if (x in ones)!=a]
                A=adj[np.ix_(r,c)]
                if not large(A): continue
                # Isolate a small ball first, then an inclusion-minimal cut.
                for radius in (1,2,3):
                    found=False
                    for y in V:
                        rr=[i for i in r if (even[i]^y).bit_count()<=radius]
                        cc=[i for i in c if (odd[i]^y).bit_count()<=radius]
                        if large(adj[np.ix_(rr,cc)]):
                            r,c=rr,cc
                            found=True
                            break
                    if found: break
                for T,U,tr in [(r,c,False),(c,r,True)]:
                    for i in T.copy():
                        u=[j for j in T if j!=i]
                        if large(adj[np.ix_(U,u) if tr else np.ix_(u,U)]):
                            T.remove(i)
                assert large(adj[np.ix_(r,c)])
                witness=[even[i] for i in r]+[odd[j] for j in c]
                break
            if witness is None:
                rows=sorted(set(V)-ones)
                A=sp.Matrix([[int(y in nb[x]) for y in sorted(ones)] for x in rows])
                K=m*sp.eye(len(rows))-A*A.T
                w=K.inv()*sp.ones(len(rows),1)
                assert all(t>0 for t in w) and K*w==sp.ones(len(rows),1)
                return ('STRICT',it,hex(sum(1<<x for x in ones)),rows,list(w))
            # Every translate, coordinate permutation, and complementary
            # orientation of this same parity-twisted pattern is forbidden.
            # Sample permutations deterministically to keep clauses small.
            from random import Random
            rng=Random(it)
            maps={tuple(range(n))}
            for _ in range(7):
                p=list(range(n)); rng.shuffle(p); maps.add(tuple(p))
            for p in maps:
                W=[sum(1<<p[j] for j in range(n) if x>>j&1) for x in witness]
                for t in V:
                    L=[lit(x^t,x.bit_count()%2==0) for x in W]
                    S.add_clause(L)
                    S.add_clause([-i for i in L])
        return ('timeout',it,round(monotonic()-start,2))

# All new seven-dimensional profiles: a minimal block has size <= s < m.
for shape in [(1,1,2,3),(1,2,2,2),(1,1,1,1,3),(1,1,1,2,2),(1,1,1,1,1,2)]:
    print(shape,test(7,shape,44),flush=True)
```
