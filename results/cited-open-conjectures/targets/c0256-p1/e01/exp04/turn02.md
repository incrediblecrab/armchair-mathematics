```python
from itertools import combinations_with_replacement
from time import monotonic
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Row r consists of blocks [Lj,L(j+1)-1] in its high coordinate.
# For powers of two L >= 16, the following compression is EXACT at every L.
# Write x/(BL) = j + (u+r/B)/L, 0 <= u < L. For three generators the
# fractional parts give three pair carries and one triple carry. There
# are just ten possibilities: triple carry 0 forces all pairs 0; triple
# carry 2 forces all pairs 1; triple carry 1 permits any pair pattern.
# Every pattern is realizable regardless of the three low residues.
def signature(v, den):
    x,y,z = v
    return ((x+y)//den, (x+z)//den, (y+z)//den, (x+y+z)//den)

from itertools import product
templates = {}
for v in product(range(4), repeat=3):
    templates.setdefault(signature(v,4), v)
assert len(templates) == 10
# Choose u_i = (L/4)*v_i. Adding the three low fractions r_i/(BL)
# cannot bridge a gap of 1/4, as 3/L < 1/4.
patterns = sorted(templates)

def direct(B,Q,L,active):
    N=B*Q*L
    A=sum(1<<x for x in range(N) if active[(x//(B*L))*B+x%B])
    mask=(1<<N)-1
    def back(S,z):
        return (S>>z) | ((S<<(N-z))&mask)
    def bits(S):
        while S:
            q=S&-S
            yield q.bit_length()-1
            S-=q
    bad=[]
    for z in bits(A):
        D=A&back(A,z)
        if any(D&back(D,x) for x in bits(D)):
            bad.append(z)
    return A.bit_count(),bad

def search(B,Q,exception_cap,seconds):
    K=B*Q
    pool=IDPool(start_from=K+1)
    start=monotonic()
    with Solver(name='cadical195') as s:
        def atmost(xs,n):
            if n<len(xs):
                s.append_formula(CardEnc.atmost(xs,bound=n,vpool=pool,
                                     encoding=EncType.seqcounter).clauses)
        V=list(range(1,K+1))
        atmost([-v for v in V], K-(5*K//8+1))
        partial=[]
        for r in range(B):
            row=[1+j*B+r for j in range(Q)]
            p=pool.id(); partial.append(p)
            rises=[]
            for j,b in enumerate(row):
                a=row[j-1]; e=pool.id(); rises.append(e)
                s.add_clause([a,-b,e])
                s.add_clause([-e,p])
            atmost(rises,2)
        atmost(partial,exception_cap)

        def plus(a,b):
            return ((a//B+b//B)%Q)*B + ((a%B+b%B)%B)
        def shifted(a,d):
            return (a+B*d)%K
        def cells(a,b,c):
            ab,ac,bc=plus(a,b),plus(a,c),plus(b,c)
            abc=plus(ab,c)
            for i,j,k,t in patterns:
                yield (a,b,c,shifted(ab,i),shifted(ac,j),shifted(bc,k),
                       shifted(abc,t))
        def forbid(edge):
            s.add_clause([-(v+1) for v in edge])

        # Seed short, particularly strong obstructions, including cases
        # where different actual generators occupy the same coarse cell.
        seed=set()
        for a,b in product(range(K),repeat=2):
            for e in cells(a,a,b):
                f=frozenset(e)
                if len(f)<=5:
                    seed.add(f)
        for e in sorted(seed,key=lambda e:(len(e),tuple(sorted(e)))):
            forbid(e)
        del seed
        abc=np.array(list(combinations_with_replacement(range(K),3)),
                     dtype=np.int16).T
        a,b,c=abc
        ab,ac,bc=plus(a,b),plus(a,c),plus(b,c)
        abc0=plus(ab,c)
        models=cuts=0
        while monotonic()-start<seconds:
            s.conf_budget(18000)
            sat=s.solve_limited()
            if sat is None:
                continue
            if not sat:
                print("EXHAUSTED",B,Q,"partial_cap",exception_cap,
                      "all powers L>=16; no size >",5*K//8,"of",K,
                      "cells; models",models,"learned cube clauses",cuts,flush=True)
                return
            model=set(s.get_model())
            on=np.array([v in model for v in V],dtype=bool)
            models+=1
            ix=np.flatnonzero(on[a]&on[b]&on[c])
            found=set()
            for i,j,k,t in patterns:
                d,e,f,g=(shifted(ab[ix],i),shifted(ac[ix],j),
                         shifted(bc[ix],k),shifted(abc0[ix],t))
                good=np.flatnonzero(on[d]&on[e]&on[f]&on[g])
                if good.size:
                    # Include dispersed obstructions rather than thousands
                    # of variants sharing the same first generator.
                    take=good[np.linspace(0,good.size-1,min(96,good.size),
                                          dtype=int)]
                    I=ix[take]
                    for edge in zip(a[I],b[I],c[I],d[take],e[take],f[take],g[take]):
                        found.add(frozenset(map(int,edge)))
            if not found:
                size,bad=direct(B,Q,16,on)
                assert size==16*int(on.sum()) and not bad
                print("COUNTEREXAMPLE", "N",16*K,"B",B,"L",16,"size",size,
                      "active block indices by row",
                      [np.flatnonzero(on[r::B]).tolist() for r in range(B)],
                      "bad shifts",bad,flush=True)
                return True
            for edge in sorted(found,key=lambda e:(len(e),tuple(sorted(e)))):
                forbid(edge)
            cuts+=len(found)
        print("INCOMPLETE",B,Q,exception_cap,"models",models,"cuts",cuts,flush=True)

for args in [(8,4,8,15),(8,8,8,40),(16,4,5,45),(8,16,5,65),
             (16,8,5,75)]:
    if search(*args):
        break
```
