```python
from functools import lru_cache, reduce
from itertools import combinations
from operator import or_
from collections import Counter
import time, numpy as np
from pysat.solvers import Solver

def norm(t):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in t)
def union(it): return reduce(or_,it,0)
def indices(x):
    while x:
        a=x&-x; x-=a
        yield a.bit_length()-1
@lru_cache(None)
def disks(b,i):
    if b==2: return ((),) if not i else ()
    out=[]
    for j in range(1,b-1):
        for h in range(i+1):
            for A in disks(j+1,h):
                a=tuple(tuple(v if v<=j else b+v-j-1 for v in f) for f in A)
                for B in disks(b-j,i-h):
                    z=tuple(tuple(v+j if v<b-j else b+h+v-(b-j) for v in f) for f in B)
                    out.append(((0,j,b-1),)+a+z)
    if i: out.extend(((0,b-1,b),)+D for D in disks(b+1,i-1) if not any(0 in f and b-1 in f for f in D))
    return tuple(out)
def minimal(xs):
    ans=[]
    for x in sorted(set(xs),key=lambda q:(q.bit_count(),q)):
        if not any(y&x==y for y in ans): ans.append(x)
    return ans
@lru_cache(None)
def parts(g):
    k=len(g); runs=[]
    for i,c in enumerate(g):
        if not i or c!=g[i-1]: runs.append([])
        runs[-1].append(i)
    if len(runs)>1 and g[-1]==g[0]: runs[0]+=runs.pop()
    m=len(runs); quads=list(combinations(range(m),4))
    def nc(p): return not any(p[a]==p[c]!=p[b]==p[d] for a,b,c,d in quads)
    def rec(p):
        j=len(p)
        if j==m:
            if nc(p):
                for a,b in combinations(range(max(p)+1),2):
                    if g[runs[p.index(a)][0]]==g[runs[p.index(b)][0]] and nc(tuple(a if z==b else z for z in p)):
                        return
                yield [tuple(i for j,R in enumerate(runs) if p[j]==z for i in R) for z in range(max(p)+1)]
        else:
            for z in range(max(p,default=-1)+2):
                if z not in p or g[runs[p.index(z)][0]]==g[runs[j][0]]:
                    yield from rec(p+(z,))
    return tuple(rec(()))

def run(k,I):
    start=time.monotonic()
    T=[(0,)]
    for _ in range(k-1):
        T=[t+(x,) for t in T for x in range(min(3,max(t)+1)+1) if x!=t[-1]]
    T=[t for t in T if t[0]!=t[-1]]
    tid={t:j for j,t in enumerate(T)}
    n=len(T); full=(1<<n)-1
    # A hypothetical arbitrary cap can be given a closing outer edge (k-1,0),
    # parallel if needed. The resulting loopless plane graph has P on its outer cycle.
    allcaps={}; nochord={}; cores=Counter()
    for i in range(I+1):
        h=4**i
        cs=np.asarray(T,dtype=np.uint8).T
        C=[np.repeat(row,h) for row in cs]+[np.tile(np.arange(h)//(4**j)%4,n) for j in range(i)]
        @lru_cache(None)
        def tri(f):
            a,b,c=f
            ok=(C[a]!=C[b])&(C[b]!=C[c])&(C[c]!=C[a])
            return int.from_bytes(np.packbits(ok,bitorder="little").tobytes(),"little")
        for D in disks(k,i):
            cores[i]+=1
            q=(1<<(n*h))-1; chordless=True
            for f in D:
                f=tuple(sorted(f)); q&=tri(f)
                if chordless:
                    chordless=not any(b<k and 1<b-a<k-1 for a,b in combinations(f,2))
            if i==0: mask=q
            elif i==1:
                mask=union(1<<j for j in range(n) if (q>>(4*j))&15)
            else:
                z=np.frombuffer(q.to_bytes(n*h//8,"little"),dtype=np.uint8).reshape(n,h//8)
                mask=int.from_bytes(np.packbits(z.any(axis=1),bitorder="little").tobytes(),"little")
            assert mask
            allcaps.setdefault(mask,D)
            if chordless: nochord.setdefault(mask,D)
    mins=minimal(allcaps); chordmins=minimal(nochord)
    eq={(a,b):sum(1<<j for j,t in enumerate(T) if t[a]==t[b])
        for a,b in combinations(range(k),2) if 1<b-a<k-1}
    # A chordless actual cap can be glued to a signed auxiliary polygon:
    # contract its equality diagonals in the exterior and retain the other
    # diagonals as inequalities. A feasible signed pattern collapses neither
    # a cycle edge nor any other inequality, and the cap has no chord to collapse.
    signed=set()
    for D in disks(k,0):
        diag=sorted({tuple(sorted((a,b))) for f in D for a,b in combinations(f,2)
                     if 1<abs(b-a)<k-1})
        patterns=[full]
        for edge in diag:
            e=eq[edge]
            patterns=[p&q for p in patterns for q in (e,full^e) if p&q]
        signed.update(patterns)
    # A stronger signed auxiliary: chord contractions in any enumerated
    # exterior disk. Keeping all its other edges can collapse an edge and
    # might impose unrecorded terminals equal; compute quotient traces
    # explicitly, rather than deriving them from proper traces of that disk.
    must=minimal(list(signed)+mins+list(eq.values()))
    rules=[]
    for t in T:
        row=[]
        for d in (1,2,3):
            opts=[]
            for B in parts(tuple(x not in (0,d) for x in t)):
                ss=[t]
                for U in B:
                    ss += [tuple(c^d if j in U else c for j,c in enumerate(s)) for s in ss]
                opts.append(union(1<<tid[norm(s)] for s in ss))
            row.append(minimal(opts))
        rules.append(row)
    assert all(all(any(q&x==q for q in opts) for j in indices(x) for opts in rules[j]) for x in allcaps)
    assert all(all(x&q for q in must) for x in nochord)
    # SAT looks for ANY abstract Kempe-stable cap signature that does not
    # contain an enumerated cap signature. UNSAT is a size-independent cover.
    def solve(chordless):
        required=must if chordless else mins
        av=n; optvar={}; cnf=[]
        for j,row in enumerate(rules):
            for opts in row:
                if (1<<j) in opts: continue
                cl=[-j-1]
                for opt in opts:
                    if opt not in optvar:
                        av+=1; optvar[opt]=av
                        cnf.extend([[-av,b+1] for b in indices(opt)])
                    cl.append(optvar[opt])
                cnf.append(cl)
        cnf.extend([[j+1 for j in indices(q)] for q in required])
        cnf.extend([[-j-1 for j in indices(q)] for q in mins])
        with Solver(name="g4",bootstrap_with=cnf) as s:
            # Beyond this deterministic conflict budget report unknown, not UNSAT.
            s.conf_budget(180000)
            ok=s.solve_limited()
            if ok is not True: return ("UNSAT" if ok is False else "budget",)
            used={j for j in range(n) if s.get_model()[j]>0}
            for j in sorted(used):
                if s.solve(assumptions=[-u-1 for u in range(n) if u not in used or u==j]):
                    used={u for u in range(n) if s.get_model()[u]>0}
            return ("remains",len(used),["".join(map(str,T[u])) for u in sorted(used)][:16])
    print("k,cycle trace orbits,cap cores by interior,count signatures/minima,chordless signatures/minima,signed requirements after inclusion,unrestricted cover test,chordless cover test,sec:",
          k,n,dict(cores),[len(allcaps),len(mins)],[len(nochord),len(chordmins)],len(must),
          solve(False),solve(True),round(time.monotonic()-start,2),flush=True)
    disks.cache_clear()
for k,I in ((4,3),(5,3),(6,3),(7,2),(8,2)): run(k,I)
```
