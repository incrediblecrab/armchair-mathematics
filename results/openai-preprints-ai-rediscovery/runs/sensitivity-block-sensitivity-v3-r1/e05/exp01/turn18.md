```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
import numpy as np
from pysat.solvers import Solver

# Turn 17 left only W=15,H=4 at caps (2,4). Reconstruct just that slice.
r, N, W, H = 8, 256, 15, 4
choices = sorted((a for a in range(1,N) if a.bit_count()>1),
                 key=lambda a:(a.bit_count(),a))
bits = {a:tuple(i for i in range(r) if a>>i&1) for a in choices}
odd = np.array([[(a&b).bit_count()%2 for b in range(N)] for a in range(N)],dtype=np.int16)

def basis(xs):
    p = {}
    out = []
    for a in xs:
        z = int(a)
        while z:
            k = z.bit_length()
            if k not in p:
                p[k] = z
                out.append(int(a))
                break
            z ^= p[k]
    return out

def span(bs):
    p = [0]
    for b in basis(bs): p += [x^b for x in p]
    return p

def profiles():
    for du in range(H+1):
        for su in range(r-du+1):
            U = [2]*du+[1]*su+[0]*(r-du-su)
            used = sum(U)
            if 2*(H-du)>W-used or 2*(W-used)>3*r-used: continue
            deg = U.copy()
            cols = [(1<<i,m) for i,m in enumerate(U) if m]
            ties = [sum(1<<j for j in range(i) if U[j]==m) for i,m in enumerate(U)]
            def dfs(start,left,h,slack,ties):
                if left==0:
                    if h==0 and len(basis(a for a,m in cols))==r and \
                       len(basis(a for a,m in cols if m==2))==H:
                        yield cols.copy()
                    return
                for z in range(start,len(choices)):
                    a=choices[z]; J=bits[a]; excess=len(J)-2
                    if excess>slack: break
                    if any((a&ties[i])!=ties[i] or deg[i]==3 for i in J): continue
                    nt=[t & (a if a>>i&1 else 255^a) for i,t in enumerate(ties)]
                    for m in (1,2):
                        if m==2 and (not h or any(deg[i]>=2 for i in J)): continue
                        hh=h-(m==2)
                        if left-m<2*hh or m*excess>slack: continue
                        for i in J: deg[i]+=m
                        cols.append((a,m))
                        yield from dfs(z+1,left-m,hh,slack-m*excess,nt)
                        cols.pop()
                        for i in J: deg[i]-=m
            yield from dfs(0,W-used,H-du,3*r-used-2*(W-used),ties)

def candidates():
    for cols in profiles():
        C=[a for a,m in cols]; ms=np.array([m for a,m in cols])
        cut=ms@odd[C]
        strict=basis(np.flatnonzero(cut<3))
        if len(strict) not in (5,6): continue
        spec=set(span(strict))|set(map(int,np.flatnonzero(cut<=3)))
        spec=sorted(spec)
        lb=Fraction(0)
        for a,m in cols:
            ds=[int(cut[b]) for b in spec if odd[a,b]]
            if not ds: break
            lb+=Fraction(m,min(len(ds),1<<(max(ds)-1)))
        else:
            if lb<=Fraction(8,3): yield cols,spec

def minimal_overweight(cols,k):
    for l in range(1,k+2):
        for S in combinations(cols,l):
            w=sum(m for _,m in S)
            if w>k and w-min(m for _,m in S)<=k:
                yield [a for a,_ in S]

# For any nonperiod v, D_v g has Fourier support contained in
# {b in spec : b.v=1}. It is therefore invariant on the annihilator F_v
# of that set. A nonzero value pins *opposite constant flats* of shape
# F_v and v+F_v. Use translation only to test existence of a period-free
# table, not a packing at the translated base.
def search(cols,spec):
    families=[]
    for v in range(1,N):
        S=[b for b in spec if odd[v,b]]
        if not S: return "forced period",0
        bs=basis(S)
        flat=list(map(int,np.flatnonzero(~odd[bs].any(axis=0))))
        families.append((len(bs),len(S),v,flat))
    families.sort()
    k,n,v,F=families[0]
    with Solver(name='cadical195') as sol:
        for x in F:
            sol.add_clause([-(1+x)])
            sol.add_clause([1+(x^v)])
        for k,sign in [(2,1),(4,-1)]:
            for S in minimal_overweight(cols,k):
                for x in range(N):
                    sol.add_clause([sign*(1+x)]+[-sign*(1+(x^a)) for a in S])

        # Enforce derivative invariance on small-dimensional mode spans.
        # For a given v only one pair per pair of F_v-cosets is needed.
        for k,n,v,F in families:
            if k>4: break
            unseen=set(range(N))
            while unseen:
                x=min(unseen); y=x^v
                X,Y=1+x,1+y
                for w in F:
                    i=x^w; j=y^w
                    unseen.discard(i); unseen.discard(j)
                    if w==0: continue
                    A,B=1+i,1+j
                    for clause in [[X,-Y,-A],[X,-Y,B],[-X,Y,A],[-X,Y,-B],
                                   [A,-B,-X],[A,-B,Y],[-A,B,X],[-A,B,-Y]]:
                        sol.add_clause(clause)

        fresh=N
        rounds=0
        while sol.solve():
            rounds+=1
            g=[v>0 for v in sol.get_model()[:N]]
            per=next((v for _,_,v,_ in families if all(g[x]==g[x^v] for x in range(N))),None)
            if per is None: return "period-free completion",rounds
            # A nonperiod has at least one mismatching pair. Flat invariance
            # is not needed for this lazy clause.
            aux=[]
            for x in range(N):
                y=x^per
                if x<y:
                    fresh+=1; aux.append(fresh)
                    sol.add_clause([-fresh,1+x,1+y])
                    sol.add_clause([-fresh,-(1+x),-(1+y)])
            sol.add_clause(aux)
        return "UNSAT",rounds

hist=Counter()
count=0
for cols,spec in candidates():
    count+=1
    state,rounds=search(cols,spec)
    hist[state]+=1
    if state=="period-free completion": print("remaining:",cols,flush=True)
print("profiles",count,"results",dict(hist))
assert count==39
```
