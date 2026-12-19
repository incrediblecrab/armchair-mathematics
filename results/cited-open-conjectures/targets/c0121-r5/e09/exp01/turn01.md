```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
import shutil, tempfile

work = Path(tempfile.mkdtemp(prefix="octagon_glue_"))
print("work", str(work), "compilers", [(c, shutil.which(c)) for c in ("g++", "clang++")])
def edge(a,b):
    return min(a,b), max(a,b)
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b
bd={edge(i,(i+1)%8) for i in range(8)}
diags=sorted(set(combinations(range(8),2))-bd)
def image(T,k,h):
    return tuple(sorted(edge((k+h*a)%8,(k+h*b)%8) for a,b in T))
seeds=[T for T in combinations(diags,5) if all(not cross(e,f) for e,f in combinations(T,2))]
reps=sorted({min(image(T,k,h) for k in range(8) for h in (-1,1)) for T in seeds})
assert (len(seeds),len(reps))==(132,12)
Z=(0,)*6
E=[tuple(int(i==j) for i in range(6)) for j in range(6)]
def mul(A,B):
    C=Counter()
    for a,c in A.items():
        for b,d in B.items():
            C[tuple(x+y for x,y in zip(a,b))]+=c*d
    return C
def ptolemy(T,k):
    mark=edge(k,(k+1)%8)
    @lru_cache(None)
    def p(e):
        if e in T: return Counter({E[T.index(e)]:1})
        if e in bd: return Counter({E[5] if e==mark else Z:1})
        f=next(f for f in T if cross(e,f))
        a,b,c,d=sorted(e+f)
        S=mul(p((a,b)),p((c,d)))+mul(p((a,d)),p((b,c)))
        i=T.index(f)
        return Counter({u[:i]+(u[i]-1,)+u[i+1:]:v for u,v in S.items()})
    A={e:p(e) for e in sorted(bd|set(diags))}
    for a,b,c,d in combinations(range(8),4):
        assert mul(A[a,c],A[b,d])==mul(A[a,b],A[c,d])+mul(A[a,d],A[b,c])
    return A

stats=Counter()
for n,T in enumerate(reps):
    base=ptolemy(T,7)
    non=[e for e in diags if e not in T]
    with (work/f"seed{n}.txt").open("w") as out:
        print(*(v for e in T for v in e),file=out)
        print(len(non),file=out)
        for e in non:
            A=base[e]
            print(*e,len(A),file=out)
            for u,c in sorted(A.items()):
                assert 0<=u[5]<=1
                print(*u,c,file=out)
    slopes=[set() for e in T]
    for k in range(8):
        A=base if k==7 else ptolemy(T,k)
        eps=1 if k==7 else (-1)**(k+1)
        h=[0 if i<=k else (-1)**(i-k-1) for i in range(8)]
        hs=[h[a]+h[b] for a,b in T]
        for j in range(5): slopes[j].add(-eps*hs[j])
        for (a,b),P in base.items():
            # Directly verify the affine exponent transformation for this actual mark.
            Q={u[:5]+(eps*u[5]+h[a]+h[b]-sum(x*y for x,y in zip(u[:5],hs)),):c
               for u,c in P.items()}
            assert Q==A[a,b]
        for e in non:
            for D in range(5):
                P=Counter()
                for u,c in A[e].items():
                    for i in range(D+1):
                        P[u[:5]+(u[5]+i,)]+=c*comb(D,i)
                for j in range(6):
                    rows=defaultdict(dict)
                    for u,c in P.items(): rows[u[:j]+u[j+1:]][u[j]]=c
                    for row in rows.values():
                        lo,hi=min(row),max(row)
                        assert len(row)==hi-lo+1
                        stats["rows"]+=1
                        for q in range(lo+1,hi):
                            assert row[q]**2>=row[q-1]*row[q+1]
                            stats["triples"]+=1
                stats["marked_product_D"]+=1
    for (a,b),S in zip(T,slopes):
        if (b-a)%2:
            assert S=={0,(-1)**(b+1)}
    print(n,T,"directions and exact shears",[(j,sorted(S)) for j,((a,b),S) in enumerate(zip(T,slopes)) if (b-a)%2])
print("weighted Ptolemy identities",12*8*70,"degree-one direct glue baseline",dict(stats),flush=True)
```
