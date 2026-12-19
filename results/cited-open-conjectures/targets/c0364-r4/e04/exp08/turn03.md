```python
from itertools import combinations, product
from time import monotonic
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Replace the two-rectangle ansatz for V by an arbitrary reversible rational
# direction. At an integral midpoint A it must annihilate every zero slack.
# Nullity >= 2 over Q implies nullity >= 2 mod 2, by the minor criterion.
# We search this necessary mod-2 condition, not a bounded list of V's.
def screen(n, seconds):
    start = monotonic()
    K = 4
    cells = [(r,k) for r in range(n) for k in range(r+1)]
    xi = {p:i for i,p in enumerate(cells)}
    nx = len(cells)
    nc = n*(n-1)
    nh = nx+2*nc
    N = nh+n-1
    def x(r,k): return xi.get((r,k),-1)
    def c(r,k): return nh+r-1 if k == -1 else nx+(r-1)*n+k
    def b(r,k): return -1 if r < 0 else nx+nc+r*(n-1)+k
    def ge(i,t): return 1 if t == 0 else (-1 if i < 0 else 2+K*i+t-1)
    def sel(j): return 2+K*N+j

    names, moves, patterns = [], [], []
    free = [(r,k) for r in range(1,n-1) for k in range(r)]
    for r,s in combinations(range(n),2):
        for i,j in combinations(range(r+1),2):
            X = np.zeros((n,n),dtype=np.int8)
            X[r,i]=X[s,j]=1
            X[r,j]=X[s,i]=-1
            P=X.cumsum(1)
            Q=X.cumsum(0)
            C=np.pad(P[:-1,:-1],((0,0),(1,0)))-P[1:]
            B=np.pad(Q[:-1,:-1],((1,0),(0,0)))-Q[:,1:]
            moves.append(np.concatenate((X[np.tril_indices(n)],C.ravel(),B.ravel())).astype(np.int8))
            names.append((r+1,s+1,i+1,j+1))
            H=P.cumsum(0)
            patterns.append([int(H[p])%2 for p in free])
    rects={w.tobytes() for u in moves for w in (u,-u)}
    hf={p:sel(len(moves))+j for j,p in enumerate(free)}
    ctl=sel(len(moves))+len(free)
    def req(L): return [ge(int(i),int(L[i])) for i in np.flatnonzero(L>0)]
    with Solver(name='g4') as sat:
        def clause(lits):
            z=set(lits)
            if 1 in z or any(-p in z for p in z): return
            z.discard(-1)
            sat.add_clause(list(z))
        sat.add_clause([1])
        for i in range(N):
            for t in range(2,K+1): clause([-ge(i,t),ge(i,t-1)])
        for r in range(n):
            for k in range(r,n-1): clause([-ge(b(r,k),1)])
        def equal(a,b_,c_,d):
            for a,b_,c_,d in ((a,b_,c_,d),(c_,d,a,b_)):
                for t in range(1,K+1):
                    for h in range(t+1):
                        for j in range(1,t+1):
                            clause([-ge(a,h),-ge(b_,t-h),ge(c_,j),ge(d,t+1-j)])
        for r in range(1,n):
            for k in range(n):
                equal(c(r,k),x(r,k),c(r,k-1),x(r-1,k-1))
                if k:
                    equal(b(r,k-1),x(r,k),b(r-1,k-1),x(r-1,k-1))
                    equal(c(r,k),b(r-1,k-1),c(r,k-1),b(r,k-1))
        clause([sel(j) for j in range(len(moves))])
        for i,j in combinations(range(len(moves)),2): clause([-sel(i),-sel(j)])
        for j,u in enumerate(moves):
            for p in req(np.abs(u)): clause([-sel(j),p])
            for w in (u,-u): clause([sel(j)]+[-p for p in req(-w)])
        seen=set()
        for i,j in combinations(range(len(moves)),2):
            for w in (moves[i]+moves[j],moves[i]-moves[j]):
                for v in (w,-w):
                    key=v.tobytes()
                    if key not in seen and key not in rects:
                        seen.add(key)
                        clause([-p for p in req(-v)])

        # H[r,k] is the double prefix sum of the displacement. Its values on
        # 'free' are arbitrary integral coordinates on the margin kernel;
        # all other H entries are zero. Every slack change uses <=4 entries.
        def parity(i, coords):
            vs=[hf[p] for p in coords if p in hf]
            vs=sorted(v for v,h in Counter(vs).items() if h%2)
            for bits in product((0,1),repeat=len(vs)):
                if sum(bits)%2:
                    clause([ge(i,1)]+[-v if bit else v for v,bit in zip(vs,bits)])
            return vs
        eq=[]
        for r,k in cells:
            eq.append(parity(x(r,k),[(r,k),(r-1,k),(r,k-1),(r-1,k-1)]))
        for r in range(1,n):
            for k in range(n):
                eq.append(parity(c(r,k),[(r-1,k-1),(r-2,k-1),(r,k),(r-1,k)]))
        for r in range(n):
            for k in range(n-1):
                eq.append(parity(b(r,k),[(r-1,k),(r-1,k-1),(r,k+1),(r,k)]))
        # Verify the parity matrices against direct LR slack differences.
        for u,pat in zip(moves,patterns):
            bits={hf[p]:bit for p,bit in zip(free,pat)}
            assert all((sum(bits[v] for v in row)-int(s))%2==0 for row,s in zip(eq,u))
        clause([-ctl]+list(hf.values()))
        for j,pat in enumerate(patterns):
            # Add U modulo 2 to normalize one coordinate to zero.
            pivot=free[pat.index(1)]
            clause([-ctl,-sel(j),-hf[pivot]])
        assert sat.solve(assumptions=[-ctl,sel(0)])

        hist=Counter()
        examples=[]
        for j in range(len(moves)):
            if monotonic()-start > seconds: break
            sat.conf_budget(30000)
            res=sat.solve_limited(assumptions=[ctl,sel(j)])
            if res is True:
                hist["parity survivor"]+=1
                if len(examples)<3:
                    pos=set(sat.get_model())
                    examples.append((names[j],[p for p,v in hf.items() if v in pos],
                                     [i for i in range(nh) if ge(i,1) in pos]))
            elif res is False: hist["excluded for arbitrary reversible V"]+=1
            else: hist["conflict cutoff"]+=1
        print("n",n,"marked rectangles",len(moves),dict(hist),
              "untried",len(moves)-sum(hist.values()),"sample abstract models",examples,
              "seconds",round(monotonic()-start,1),flush=True)

for n,seconds in [(5,12),(6,35),(7,85),(8,115)]:
    screen(n,seconds)
```
