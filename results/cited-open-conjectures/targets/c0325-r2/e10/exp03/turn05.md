```python
from itertools import combinations, product, permutations
from collections import defaultdict, Counter
from math import gcd
from time import monotonic
from pysat.solvers import Solver

# h=z. These eight private directions include both orientations of the
# 2:1 slopes. Enumerate direction colorings up to square symmetry and swap.
dirs = [(1,0),(0,1),(1,1),(1,-1),(2,1),(2,-1),(1,2),(1,-2)]
def canon_dir(a,b):
    return (a,b) if a>0 or (a==0 and b>0) else (-a,-b)
G = {tuple(dirs.index(canon_dir(s*(b if swap else a),t*(a if swap else b)))
           for a,b in dirs)
     for swap,s,t in product((False,True),(-1,1),(-1,1))}
def orbit(C):
    return {sum(1<<g[i] for i in range(8) if C>>i&1)^flip
            for g in G for flip in (0,255)}
patterns = [c for c in range(256) if 2<=c.bit_count()<=6 and c==min(orbit(c))]
print("direction color orbits",len(patterns),flush=True)

def universe(m):
    # All primitive (a,b,c) with private direction in dirs, allowing half
    # levels for axes and diagonals, in addition to the integer levels.
    lines=[]
    for j,(a,b) in enumerate(dirs):
        for scale in range(1,1+2//max(abs(a),abs(b))):
            for c in range(-m,m+1):
                if gcd(scale,abs(c))==1:
                    lines.append((scale*a,scale*b,c,j))
    verts=defaultdict(set)
    for i,k in combinations(range(len(lines)),2):
        a,b,c,j=lines[i]; A,B,C,J=lines[k]
        d=a*B-A*b
        if d:
            u=b*C-B*c; v=c*A-C*a
            g=gcd(u,v,d)*(1 if d>0 else -1)
            verts[u//g,v//g,d//g].update((i,k))
    return lines,[tuple(sorted(f)) for f in verts.values()]

def clauses(lines,F,C,allowed_safe=0):
    # Each finite vertex with >=2 selected of a color needs exactly one
    # opposite. A chosen line is privately unsafe iff at least one of its
    # vertices has >=2 of the opposite color.
    n=len(lines); nv=n
    col=[(C>>j)&1 for a,b,c,j in lines]
    cnf=[]; witnesses=[[] for _ in lines]
    for f in F:
        groups=[[i+1 for i in f if col[i]==e] for e in (0,1)]
        flags=[]
        for i in range(2):
            A,B=groups[i],groups[1-i]
            if len(A)<2: continue
            if not B:
                cnf.extend([-u,-v] for u,v in combinations(A,2))
            else:
                nv+=1; w=nv; flags.append(w)
                cnf.extend([-u,-v,w] for u,v in combinations(A,2))
                cnf.append([-w]+B)
                cnf.extend([-w]+[v for v in A if v!=u] for u in A)
                for v in B: witnesses[v-1].append(w)
        if len(flags)==2: cnf.append([-flags[0],-flags[1]])
    for e in (0,1): cnf.append([i+1 for i in range(n) if col[i]==e])
    for i,ws in enumerate(witnesses): cnf.append([-(i+1)]+ws)
    return cnf,col

start=monotonic()
for m in (3,5,8,12):
    lines,F=universe(m)
    stats=Counter(); uncertain=[]; worst=0
    print("offset bound",m,"lines",len(lines),"finite vertices",len(F),flush=True)
    for C in patterns:
        if monotonic()-start>235: break
        cnf,col=clauses(lines,F,C)
        with Solver(name='cadical195',bootstrap_with=cnf) as s:
            s.conf_budget(18000)
            res=s.solve_limited()
            worst=max(worst,s.accum_stats()['conflicts'])
            stats[str(res)]+=1
            if res is None: uncertain.append(C)
            if res:
                pos={v for v in s.get_model() if v>0}
                seed=[[lines[i][:3] for i in range(len(lines)) if col[i]==e and i+1 in pos]
                      for e in (0,1)]
                print("relative core; singleton (0,0,1)",seed,flush=True)
                break
    print("results",dict(stats),"budgeted masks",uncertain,"worst conflicts",worst,
          "elapsed",round(monotonic()-start,1),flush=True)
    if stats['True'] or monotonic()-start>235: break
```
