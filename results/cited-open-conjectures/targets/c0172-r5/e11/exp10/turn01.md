```python
from pathlib import Path
import tempfile, sys
work = Path(tempfile.mkdtemp(prefix="two_seams_")).resolve()
print("work", work, flush=True)
src = r'''
from itertools import combinations
from functools import lru_cache
from math import comb, prod
from collections import Counter
import random
from pysat.solvers import Minisat22

# p_i=i, q_i=5+i. Private vertices are a,b,c,h in that order.
rim=(0,1,2,3,4,10,9,8,7,6,5,11,12)
targets={1,2,6,7}
C=tuple(range(4))
seams={tuple(sorted((i,i+1))) for i in (0,1,2,3,5,6,7,8)}
ring=(4,10,9,14)
cap=tuple((18,ring[i],ring[(i+1)%4]) for i in range(4))
outer=(0,12,11,5,15,16)
def edges(fs):
    return {tuple(sorted(e)) for f in fs for e in combinations(f,2)}
def B(fs):
    return tuple(tuple(v if v<10 else v+4 for v in f) for f in fs)
def eligible(f,side):
    return not (set(f)&(targets if side else targets|{11,12}))
def cat(n): return comb(2*n,n)//(n+1)
def gaps(S):
    return [[rim[i%13] for i in range(s,t+1)]
            for s,t in zip(S,S[1:]+(S[0]+13,))]
groups={}
for d in range(3,14):
    ss=[s for s in combinations(range(13),d)
        if {rim[i] for i in s}&{1,2} and {rim[i] for i in s}&{6,7}]
    w=[prod(cat(len(g)-2) for g in gaps(s)) for s in ss]
    from itertools import accumulate
    groups[d]=(ss,list(accumulate(w)))
def sample(r):
    # Stratify by hub degree, uniform labeled halves within the stratum.
    d=r.randrange(3,14)
    ss,cum=groups[d]
    from bisect import bisect_right
    S=ss[bisect_right(cum,r.randrange(cum[-1]))]
    fs=[]
    def polygon(g):
        if len(g)<3: return
        k=r.choices(range(1,len(g)-1),
                    weights=[cat(j-1)*cat(len(g)-2-j) for j in range(1,len(g)-1)])[0]
        fs.append((g[0],g[k],g[-1]))
        polygon(g[:k+1]); polygon(g[k:])
    for g in gaps(S):
        fs.append((13,g[0],g[-1]))
        polygon(g)
    return tuple(sorted(tuple(sorted(f)) for f in fs))
def prepare(A,D):
    E,F=edges(A),edges(D)
    if {e for e in E&F if max(e)<10}!=seams: return
    BF=B(D)
    fs=A+BF+cap
    N=[set() for _ in range(19)]
    for x,y in edges(fs):
        N[x].add(y); N[y].add(x)
    assert len(fs)==30 and sum(map(len,N))==96 and N[18]==set(ring)
    allow=tuple(f for f in A if eligible(f,0))+tuple(f for f in BF if eligible(f,1))
    return fs,N,allow
def lit(v,c): return 4*v+c+1
def lower(N,k):
    return [[lit(u,c) for u in sorted(N) for c in C if c not in forbidden]
            for forbidden in combinations(C,k-1)]
def clauses(N,marked,strong=False):
    L=[]
    for v in range(19):
        L.append([lit(v,c) for c in C])
        L.extend([-lit(v,c),-lit(v,d)] for c,d in combinations(C,2))
    L.append([lit(4,0)])  # rename colors once, for both seams together
    protected=set()
    for f in marked:
        protected.update(f)
        L.extend([-lit(u,c),-lit(v,c)] for u,v in combinations(f,2) for c in C)
    for v,n in enumerate(N[:-1]):
        if strong or v not in protected:
            L.extend(lower(n,min(3,len(n))))
    return L
def check(N,marked,col,want=True):
    n=[set(s) for s in N]
    col=list(col)
    for f in marked:
        missing=set(C)-{col[v] for v in f}
        assert len(missing)==1
        u=len(n); n.append(set(f)); col.append(missing.pop())
        for v in f: n[v].add(u)
    assert all(len({col[u] for u in ns})>=min(3,len(ns))
               for v,ns in enumerate(n) if want or v!=18)
def solve(N,marked,strong=False,center=3):
    with Minisat22(bootstrap_with=clauses(N,marked,strong)+(lower(N[18],center) if center else [])) as s:
        if not s.solve(): return None
        m=set(s.get_model())
        col=tuple(next(c for c in C if lit(v,c) in m) for v in range(19))
        check(N,marked,col,center>=3)
        return col
def spectrum(N,marked):
    # Exactly k of the four colors occur around the center. By symmetry
    # (with p4 fixed to zero), their names can be taken to be 0,...,k-1.
    ans=[]
    with Minisat22(bootstrap_with=clauses(N,marked)) as s:
        for k in range(1,5):
            act=77+k
            for c in range(k):
                s.add_clause([-act]+[lit(v,c) for v in ring])
            bans=[-lit(v,c) for v in ring for c in range(k,4)]
            if s.solve(assumptions=[act]+bans):
                m=set(s.get_model())
                col=tuple(next(c for c in C if lit(v,c) in m) for v in range(19))
                check(N,marked,col,k>=3)
                assert len({col[v] for v in ring})==k
                ans.append(k)
    return tuple(ans)
'''
(work/"join.py").write_text(src)
sys.path.insert(0,str(work))
from join import *
print("admissible labeled halves by hub degree",
      {d:x[1][-1] for d,x in groups.items()}, flush=True)
r=random.Random(14042026)
H=Counter(); spectra=Counter(); first={}; strongfail=[]; seen=set()
while len(seen)<4096:
    A,D=sample(r),sample(r)
    if (A,D) in seen: continue
    z=prepare(A,D)
    if z is None: continue
    seen.add((A,D))
    fs,N,M=z
    sig=spectrum(N,M); spectra[sig]+=1
    if sig not in first: first[sig]=(A,D)
    universal=solve(N,M,strong=True) is not None
    if not universal and len(strongfail)<40: strongfail.append((A,D))
    H[universal]+=1
    if not any(k>=3 for k in sig):
        print("unrestricted candidate",A,D,M,sig,flush=True)
        break
print("distinct ordered pairs",len(seen),"one core witness covers every allowed mask",dict(H))
print("maximally allowed marking, exact center-neighborhood sizes",dict(spectra))
print("examples",[(s,first[s]) for s in sorted(first,key=lambda s:(len(s),s))[:3]])
(work/"examples.txt").write_text(repr((first,strongfail)))
```
