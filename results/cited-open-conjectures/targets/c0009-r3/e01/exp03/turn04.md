```python
from itertools import combinations
from time import monotonic
from math import comb
from random import Random
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
rng = Random(9428)
seed = [int(x, 16) for x in
        "0 1 3 7 f 1f 3f 19 99 199 399 781 f99 908 3f80 7f80 ea00 1ed00 3e808 7e800 66 1fa000 300066 701066 ff2000 1f00066 3ff2000".split()]
n = 28
R = {e: u for u, e in enumerate(combinations(range(n), 2), 1)}
top = len(R)
F = [[R[a,b], R[b,c], R[c,d], R[a,d]] for a,b,c,d in combinations(range(n),4)]
T = {}
for d in range(1,n):
    for i in range(n-d):
        j = i+d
        for z in (0,1):
            skip = (i,j-1,0) if z==0 else (i+1,j,1)
            take = (i+1,j,1) if z==0 else (i,j-1,0)
            for t in range(2,min(8,d+1)+1):
                top += 1
                u = T[i,j,z,t] = top
                if t<=d:
                    F.append([-T[skip+(t,)],u])
                if t==2:
                    F.append([-R[i,j],u])
                else:
                    F.extend([[-R[i,j],-T[take+(t-1,)],u],[-u,T[i,j,z,t-1]]])
            if d>=8:
                F.append([-R[i,j],-T[take+(8,)]])
print("K28 unrestricted rank CNF:",top,len(F),flush=True)

def certificate(s):
    pos = set(s.get_model())
    rows = [sum(1<<i for i in range(j) if R[i,j] in pos) for j in range(n)]
    print("K28 red row masks:", " ".join(format(x,"x") for x in rows),flush=True)
    red = [[(rows[max(i,j)] >> min(i,j)) & 1 for j in range(n)] for i in range(n)]
    blue = sum(not(red[a][b] or red[b][c] or red[c][d] or red[a][d])
               for a,b,c,d in combinations(range(n),4))
    lo = hi = 0
    for a,b,c,d,e,f,g,h,i in combinations(range(n),9):
        if red[a][i]:
            lo += (red[i][b] and red[b][h] and red[h][c] and red[c][g]
                   and red[g][d] and red[d][f] and red[f][e])
            hi += (red[a][h] and red[h][b] and red[b][g] and red[g][c]
                   and red[c][f] and red[f][d] and red[d][e])
    print("direct counts:",(lo,hi,blue),"over",comb(n,9),"nine-sets and",
          comb(n,4),"four-sets",flush=True)
    assert (lo,hi,blue)==(0,0,0)

def oldred(i,j):
    return (seed[j] >> i) & 1

def search():
    # Exhaust every placement of two new vertices after deleting any one
    # seed vertex. Equal ordered K26 colorings give identical instances.
    signs = set()
    for omitted in range(27):
        old = [i for i in range(27) if i!=omitted]
        signs.add(tuple(1 if oldred(i,j) else -1 for i,j in combinations(old,2)))
    layouts = []
    for missing in combinations(range(n),2):
        retained = [i for i in range(n) if i not in missing]
        layouts.append([R[e] for e in combinations(retained,2)])
    cases = [(p,q) for p in sorted(signs) for q in range(len(layouts))]
    rng.shuffle(cases)
    done = unknown = 0
    with Solver(name="g4",bootstrap_with=F) as s:
        for p,q in cases:
            if monotonic()-start>85:
                break
            assumptions = [sign*var for sign,var in zip(p,layouts[q])]
            s.conf_budget(1200)
            ans = s.solve_limited(assumptions=assumptions)
            if ans is True:
                certificate(s)
                return
            done += ans is False
            unknown += ans is None
    print("common ordered K26:",len(signs),"distinct deletions x",len(layouts),
          "placements;",done,"restricted UNSAT,",unknown,"budget-outs,",
          len(cases)-done-unknown,"untried",flush=True)

    # Now let SAT choose BOTH deletions and insertion positions. M[i,j]
    # matches old i to new j. Every increasing partial match of size >=k
    # lies in this diagonal band. All constraints are on the matching or
    # preserve the actual colors of matched pairs; other edges stay free.
    for k,deadline in ((25,119),(23,166),(21,217),(18,279)):
        v = top
        M,drop,extra = {},[],[]
        for i in range(27):
            v += 1
            drop.append(v)
            choices = [v]
            for j in range(max(0,i-(27-k)), min(n,i+(28-k)+1)):
                v += 1
                M[i,j] = v
                choices.append(v)
            extra.append(choices)
            extra.extend([-a,-b] for a,b in combinations(choices,2))
        for ((i,j),u),((h,t),w) in combinations(M.items(),2):
            if i==h:
                continue
            if j>=t:
                extra.append([-u,-w])
            else:
                extra.append([-u,-w,R[j,t] if oldred(i,h) else -R[j,t]])
        cap = CardEnc.atmost(lits=drop,bound=27-k,top_id=v,encoding=EncType.seqcounter)
        extra.extend(cap.clauses)
        with Solver(name="g4",bootstrap_with=F+extra) as s:
            gap = rng.randrange(1,27)
            f = [j if j<gap else max(gap-1,j-1) for j in range(n)]
            phases = [u if f[i]==f[j] or oldred(f[i],f[j]) else -u
                      for (i,j),u in R.items()]
            phases.extend(u if j==i+(i>=gap) else -u for (i,j),u in M.items())
            s.set_phases(phases)
            ans = None
            while ans is None and monotonic()-start<deadline:
                s.conf_budget(8000)
                ans = s.solve_limited()
            print("common ordered K"+str(k), "status",ans,"conflicts",
                  s.accum_stats()["conflicts"],"elapsed",round(monotonic()-start,1),flush=True)
            if ans is True:
                certificate(s)
                return

search()
```
