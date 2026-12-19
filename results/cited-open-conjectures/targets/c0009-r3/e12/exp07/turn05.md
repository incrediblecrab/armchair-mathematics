```python
from itertools import combinations, combinations_with_replacement, groupby
from collections import Counter
import hashlib
import time
import numpy as np
from pysat.solvers import Solver

# Resolve the two five-unsplit-class orbits that survived the individual
# insertions in turn 4. Joint insertions must respect a common linear order.
names = "L0 L1 L2 R0 R1 R2 X1 X2".split()
blue = np.zeros((8, 8), dtype=bool)
for i, j in ([(i, 3+j) for i in range(3) for j in range(3) if i != j or i == 0]
             + [(6,1), (6,4), (7,2), (7,5), (6,7)]):
    blue[i,j] = blue[j,i] = True
red = ~blue
R = red.tolist()
bases = [(0,1,3,4,5), (0,6,2,5,4)]
deadline = time.monotonic() + 265

def ranks(pool):
    x = np.asarray(pool, dtype=np.uint8)
    l = np.ones_like(x)
    h = l.copy()
    for d in range(1, x.shape[1]):
        q = red[x[:,:-d], x[:,d:]]
        a = (h[:,d:]+1)*q
        b = (l[:,:-d]+1)*q
        np.maximum(l[:,:-d], a, out=l[:,:-d])
        np.maximum(h[:,d:], b, out=h[:,d:])
    return np.column_stack((l.max(1), h.max(1)))

def expand(tokens, base):
    return [c for c in tokens for _ in range(9 if c in base else 1)]

def forbidden(tokens, base, trace=False):
    x = expand(tokens, base)
    n = len(x)
    if n < 31:
        return None
    l, h = [1]*n, [1]*n
    if trace:
        pl = [(i,) for i in range(n)]
        ph = pl.copy()
        ids = [i for i,c in enumerate(tokens) for _ in range(9 if c in base else 1)]
    for d in range(1,n):
        for i in range(n-d):
            j = i+d
            if R[x[i]][x[j]]:
                a,b = h[j]+1,l[i]+1
                if trace:
                    pi,pj = pl[i],ph[j]
                if a>l[i]:
                    l[i]=a
                    if trace:
                        pl[i]=(i,)+pj
                if b>h[j]:
                    h[j]=b
                    if trace:
                        ph[j]=(j,)+pi
                if max(a,b)>=31:
                    if not trace:
                        return True
                    p = (pl[i] if a>=31 else ph[j])[:31]
                    s = sorted(p)
                    for refl in (False,True):
                        order = [s[~(k//2)] if bool(k%2)^refl else s[k//2] for k in range(31)]
                        if p==tuple(order):
                            break
                    else:
                        raise AssertionError("incorrect alternating traversal")
                    assert all(R[x[u]][x[v]] for u,v in zip(p,p[1:]))
                    return [tokens[t] for t in sorted({ids[u] for u in p})]
    return None

alloc = [tuple(g.count(i) for i in range(6))
         for g in combinations_with_replacement(range(6),9)
         if len(set(g))<=5]

def tokens_for(base,c,g):
    word=[]
    for i,k in enumerate(g):
        word.extend([c]*k)
        if i<5:
            word.append(base[i])
    return word

def minimize(tokens,base):
    p=forbidden(tokens,base,True)
    if p is None:
        return None
    for i in reversed(range(len(p))):
        q=p[:i]+p[i+1:]
        if forbidden(q,base):
            p=q
    assert forbidden(p,base)
    return tuple(p)

def search(base, colors, allowed, library, seconds):
    end = min(deadline,time.monotonic()+seconds)
    s=Solver(name="g4")
    s.add_clause([1])
    nv=1
    def var():
        nonlocal nv
        nv+=1
        return nv
    def clause(lits):
        q=set(lits)
        if 1 in q or any(-i in q for i in q):
            return
        s.add_clause(sorted(q-{-1},key=lambda i:(abs(i),i)))
    # Five ordered anchor tokens; each expands to nine consecutive twins.
    # Each omitted class is a chain of nine individually indexed tokens.
    chains=[[(c,0) for c in base]]+[[(c,i) for i in range(9)] for c in colors]
    nodes=sum(chains,[])
    prec={}
    for chain in chains:
        for u,v in combinations(chain,2):
            prec[u,v],prec[v,u]=1,-1
    for u,v in combinations(nodes,2):
        if (u,v) not in prec:
            a=var()
            prec[u,v],prec[v,u]=a,-a
    for u,v,w in combinations(nodes,3):
        clause([-prec[u,v],-prec[v,w],prec[u,w]])
        clause([prec[u,v],prec[v,w],-prec[u,w]])
    for c in colors:
        selectors=[]
        for g in allowed[c]:
            f=var()
            selectors.append(f)
            k=0
            for i,b in enumerate(base):
                k+=g[i]
                if k:
                    clause([-f,prec[(c,k-1),(b,0)]])
                if k<9:
                    clause([-f,prec[(b,0),(c,k)]])
        clause(selectors)
        # Five runs means at most four separated pairs of successive twins.
        sep=[var() for _ in range(8)]
        for i,a in enumerate(sep):
            for t in nodes:
                if t[0]!=c:
                    clause([-prec[(c,i),t],-prec[t,(c,i+1)],a])
        for z in combinations(sep,5):
            clause([-a for a in z])
    by={c:[u for u in nodes if u[0]==c] for c in (*base,*colors)}

    # Forbid a bad subsequence at ALL chain indices, not just the indices
    # used by the witness. Reachability follows the runs of the subsequence.
    def block(p):
        zz=[(c,len(list(g))) for c,g in groupby(p)]
        c,k=zz[0]
        prev=[(by[c][k-1],1)]
        for stage,(c,k) in enumerate(zz[1:],1):
            last=stage==len(zz)-1
            q=by[c]
            nxt=[]
            for j in ([len(q)-1] if last else range(k-1,len(q))):
                out=-1 if last else var()
                for u,v in prev:
                    clause([-v,-prec[u,q[j-k+1]],out])
                nxt.append((q[j],out))
            prev=nxt
        assert len(zz)>1

    for p in library:
        if set(p)<=set(by):
            block(p)
    iterations=0
    learned=[]
    try:
        while time.monotonic()<end:
            s.conf_budget(600)
            sat=s.solve_limited()
            if sat is None:
                continue
            if not sat:
                digest=hashlib.sha256(repr(learned).encode()).hexdigest()[:16]
                return ("UNSAT",iterations,digest)
            model=set(s.get_model())
            order=sorted(nodes,key=lambda v:sum(prec[u,v] in model for u in nodes if u!=v))
            assert all(prec[u,v] in model for u,v in combinations(order,2))
            word=[u[0] for u in order]
            assert max(Counter(c for c,_ in groupby(word) if c in colors).values())<=5
            p=minimize(word,base)
            if p is None:
                rr=ranks([expand(word,base)])[0].tolist()
                assert max(rr)<=30
                return ("SAT",iterations,rr," ".join(names[c] for c in word))
            assert p not in library
            library.add(p)
            learned.append(p)
            block(p)
            iterations+=1
        return ("UNKNOWN",iterations)
    finally:
        s.delete()

for base in bases:
    missing=sorted(set(range(8))-set(base))
    allowed={}
    for c in missing:
        aa=[]
        for k in range(0,len(alloc),192):
            u=alloc[k:k+192]
            rr=ranks([expand(tokens_for(base,c,g),base) for g in u])
            aa.extend(g for g,v in zip(u,rr.max(1)) if v<=30)
        allowed[c]=aa
    print("base",[names[c] for c in base],"viable single-label allocations",
          {names[c]:len(allowed[c]) for c in missing},flush=True)
    lib=set()
    dead=False
    pairs=sorted(combinations(missing,2),key=lambda p:len(allowed[p[0]])*len(allowed[p[1]]))
    for pair in pairs:
        result=search(base,pair,allowed,lib,15)
        print(" pair",[names[c] for c in pair],result,flush=True)
        if result[0]=="UNSAT":
            dead=True
            break
    if not dead and time.monotonic()<deadline:
        result=search(base,missing,allowed,lib,78)
        print(" all three",[names[c] for c in missing],result,flush=True)
        if result[0]=="SAT":
            # A surviving core is not a counterexample: insert and check
            # all three distinct singletons in every possible position.
            token=[names.index(c) for c in result[3].split()]
            ids=(0,1,2,4,5,6,8,9)
            core=[ids[c] for c in expand(token,base)]
            BF=np.zeros((11,11),dtype=bool)
            for i,j in ([(i,4+j) for i in range(4) for j in range(4) if i!=j or i==0]
                        + [(7+i,j) for i in (1,2,3) for j in (i,4+i)] + [(8,9),(9,10)]):
                BF[i,j]=BF[j,i]=True
            old=red
            red=~BF
            from itertools import permutations
            count=0
            best=76
            batch=[]
            def check(batch):
                rr=ranks(batch)
                j=int(np.argmin(rr.max(1)))
                return int(rr[j].max()),rr[j].tolist(),batch[j]
            finish=False
            for spots in combinations(range(75),3):
                for pp in permutations((3,7,10)):
                    u=core.copy()
                    for i,c in zip(spots,pp):
                        u.insert(i,c)
                    batch.append(u)
                if len(batch)>=192:
                    v,r,u=check(batch)
                    count+=len(batch)
                    if v<best:
                        best=v
                        print(" singleton insertions new best",count,r,u,flush=True)
                    batch=[]
                    if best<=30 or time.monotonic()>=deadline:
                        finish=True
                        break
            if batch:
                v,r,u=check(batch)
                count+=len(batch)
                if v<best:
                    best=v
                    print(" singleton insertions new best",count,r,u,flush=True)
            print(" singleton insertions tested",count,"best",best,flush=True)
            red=old
```
