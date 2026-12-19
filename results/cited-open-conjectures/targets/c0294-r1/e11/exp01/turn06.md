```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Independently replay the strict-order lemma, including the two-cycle case.
# The verifying solver only performs unit propagation, never search.
def certificate(L):
    n=sum(L); k=len(L); V=IDPool(); C=[]; parts=[]; su={}
    for p in L:
        o=len(su); P=list(range(o,o+p)); parts.append(P)
        su.update(zip(P,P[1:]+P[:1]))
    col=[[V.id(('c',i,a)) for a in range(5)] for i in range(n)]
    for i,ci in enumerate(col):
        C.append(ci)
        C.extend([-a,-b] for a,b in combinations(ci,2))
        for a in range(1,5):
            C.append([-ci[a]]+[col[j][a-1] for j in range(i)])
    for a in range(5):
        C+=CardEnc.atmost([ci[a] for ci in col],3,vpool=V,encoding=EncType.seqcounter).clauses
    E={}
    for i,j in combinations(range(n),2):
        a,b=V.id(('e',i,j)),V.id(('e',j,i))
        E[i,j],E[j,i]=a,b
        C.append([-a,-b])
        for h in range(5):
            C.extend([[-col[i][h],-col[j][h],-a],[-col[i][h],-col[j][h],-b],
                      [-col[i][h],col[j][h],a,b]])
    for i in range(n): C.append([E[i,su[i]]])
    def J(i,j): return E[i,su[j]]
    for P,Q in combinations(parts,2):
        C.extend([-J(i,j),-J(j,i)] for i,j in product(P,Q))
        for i,h in combinations(P,2):
            for j,l in combinations(Q,2):
                C.append([-J(j,i),-J(l,h),-J(i,l),-J(h,j)])
                C.append([-J(i,j),-J(h,l),-J(l,i),-J(j,h)])
    for t in range(3,k+1):
        for T in combinations(range(k),t):
            for tail in permutations(T[1:]):
                I=(T[0],)+tail
                for cut in product(*(parts[h] for h in I)):
                    C.append([-J(cut[j-1],cut[j]) for j in range(t)])
    for e,P in enumerate(parts):
        i=P[0]; opts=[]
        for j in parts[(e+1)%k]:
            b=V.id(('strict',e,j))
            C.extend([[-b,J(i,j)],[-b,E[su[i],j]]]); opts.append(b)
        C.append(opts)
    blocks=[]
    with Solver(name='g4',bootstrap_with=C) as discover:
        while discover.solve():
            mod=set(discover.get_model())
            out=[sum(1<<j for j in range(n) if i!=j and E[i,j] in mod) for i in range(n)]
            @lru_cache(None)
            def path(v,rem):
                if not rem: return () if out[v]&1 else None
                cand=out[v]&rem
                while cand:
                    b=cand&-cand; cand^=b
                    j=b.bit_length()-1; h=path(j,rem^b)
                    if h is not None: return (j,)+h
                return None
            tail=path(0,(1<<n)-2)
            assert tail is not None,(L,'non-Hamiltonian model',out)
            h=(0,)+tail
            assert sorted(h)==list(range(n)) and all(E[h[i-1],h[i]] in mod for i in range(n))
            # Only the cycle encodings, not search-generated clauses, enter the static CNF.
            cl=[-E[h[i-1],h[i]] for i in range(n)]
            blocks.append(h); discover.add_clause(cl)
    C.extend([-E[h[i-1],h[i]] for i in range(n)] for h in blocks)
    with Solver(name='g4',bootstrap_with=C,with_proof=True) as prover:
        assert not prover.solve()
        proof=prover.get_proof() or []
    added=0
    with Solver(name='m22',bootstrap_with=C) as rup:
        for line in proof+['0']:
            if line.startswith('d'): continue
            q=list(map(int,line.split()))
            assert q.pop()==0
            ok,_=rup.propagate(assumptions=[-j for j in q])
            assert not ok,('not RUP',L,added,q)
            rup.add_clause(q)
            added+=1
    return len(C),blocks,added

def lengths(n,k):
    if k==1:
        if n>=3: yield (n,)
    else:
        for p in range(3,n-3*(k-1)+1):
            for tail in lengths(n-p,k-1): yield (p,)+tail
def canon(L): return min(a[j:]+a[:j] for a in (L,L[::-1]) for j in range(len(L)))
total=Counter(); digest=sha256()
for k in range(2,6):
    for n in list(range(3*k,13))+[15]:
        for L in sorted({canon(z) for z in lengths(n,k)}):
            clauses,B,added=certificate(L)
            total['types']+=1; total['clauses']+=clauses
            total['cycle blockers']+=len(B); total['RUP additions including terminal checks']+=added
            enc=[''.join('0123456789abcde'[v] for v in h) for h in B]
            digest.update(repr((L,enc)).encode())
            print(L,"clauses",clauses,"RUP",added,"cycle blockers",','.join(enc) or '-',flush=True)
print("totals",dict(total),"blocker-list SHA256",digest.hexdigest())
```
