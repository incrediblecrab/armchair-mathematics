```python
from pathlib import Path
import importlib.util
import sys

work = Path("/tmp/mc8-ap6-vuill_46")
sys.path.insert(0, str(work))
source = r'''
import gzip
from itertools import combinations
from threading import Timer
from time import monotonic
from math import comb
from pysat.solvers import Glucose4
import experiment as X

N,V,E,T = X.N,X.V,X.E,X.T
pairs = X.pairs

def AND(f,x,y):
    if -T in (x,y): return -T
    if x == T: return y
    if y == T: return x
    z = f.var()
    f.add(-z,x); f.add(-z,y); f.add(-x,-y,z)
    return z

def OR(f,x,y):
    return -AND(f,-x,-y)

def peel(f):
    # Repeatedly remove the first active edge in each column, then the
    # last active edge in each row. Surviving round r certifies a blue
    # alternating traversal of r+1 edges by extension from the outward
    # active predecessor. Hence round 4 must leave nothing.
    active = {(i,j):-E[i][j] for i,j in pairs}
    slots = []
    for r in range(4):
        nxt = {}
        row = []
        for v in V:
            seq = ([(i,v) for i in range(v)] if r%2 == 0
                   else [(v,j) for j in range(N-1,v,-1)])
            seen = -T
            for key in seq:
                x = active.get(key,-T)
                if x == -T: continue
                z = AND(f,x,seen)
                if z != -T:
                    nxt[key] = z
                seen = OR(f,x,seen)
            if seen != -T:
                row.append(seen)
        slots.append(row)
        active = nxt
    for z in active.values():
        f.add(-z)
    assert list(map(len,slots)) == [37,36,35,34]
    misses = [-z for row in slots for z in row]
    return f.prefixes(misses,10)[-1]

def projection():
    # Project onto two 5-element ranks. Edges not increasing in anchor
    # order are necessarily blue. Try every position of the linear cut.
    # Record the least number of lower-rank entries before each occurrence
    # of the upper rank. None of the unspecified edges are fixed in the SAT.
    tab = {}
    six = list(combinations(range(10),6))
    for pos in combinations(range(10),5):
        S = set(pos)
        a = [int(i not in S) for i in range(10)]
        before = [a[:i].count(0) for i in range(10) if a[i]]
        if any(n<j for j,n in enumerate(before,1)): continue
        def blue(i,j):
            if i>j: i,j = j,i
            return a[i] >= a[j]
        for cut in range(11):
            lab = list(range(cut,10))+list(range(cut))
            if any(blue(lab[i],lab[n]) and blue(lab[n],lab[j]) and
                   blue(lab[j],lab[m]) and blue(lab[m],lab[k]) and
                   blue(lab[k],lab[l]) for i,j,k,l,m,n in six):
                continue
            key = (a[:cut].count(0),a[:cut].count(1))
            old = tab.setdefault(key,[5]*5)
            for i,b in enumerate(before):
                old[i] = min(old[i],b)
    return tab

tab = projection()

def exact(row,h):
    return ([row[h]] if h else []) + ([-row[h+1]] if h<5 else [])

def projected_ranks(f,a):
    order,q,counts = X.ranks(f,a)
    cut = N-1-a
    for r,s in combinations(range(6),2):
        A,B = counts[r],counts[s]
        gates = {}
        for h in range(6):
            for k in range(min(h,5)+1):
                cond = [-x for x in exact(A[cut],h)+exact(B[cut],k)]
                if T in cond: continue
                bounds = tab.get((h,k))
                if bounds is None:
                    f.add(*cond)
                    continue
                for j,i in enumerate(bounds,1):
                    if i<=j: continue
                    if (i,j) not in gates:
                        z = gates[i,j] = f.var()
                        for ap,bp in zip(A,B):
                            f.add(-z,-bp[j],ap[i])
                    f.add(*cond,gates[i,j])

    # A full anchor's blue non-neighbour sees red into every rank.
    # All its red links into the neighbourhood are on ONE side, by
    # the prefix/suffix rank argument in experiment.py. Project onto
    # that outsider and each rank clique in the actual linear order.
    for t,x in enumerate(order):
        early = f.var()  # early => mandatory blue to earlier neighbours
        for u in order[:t]:
            f.add(E[a][x],-early,-E[a][u],-E[u][x])
        for u in order[t+1:]:
            f.add(E[a][x],early,-E[a][u],-E[u][x])
        for A in counts:
            for p in range(6):
                # Insert x just after p clique vertices in cyclic order.
                for h in range(6):
                    if (t<cut and p>h) or (t>=cut and p<h): continue
                    seq = list(range(5))
                    seq.insert(p,5)
                    m = h + int(t<cut)
                    seq = seq[m:] + seq[:m]
                    trav = [seq[i] for i in (0,5,1,4,2,3)]
                    z = trav.index(5)
                    req = trav[max(0,z-1):z]+trav[z+1:z+2]
                    neg = [-b for b in exact(A[t],p)+exact(A[cut],h)]
                    if all(i<p for i in req) or p==5:
                        f.add(E[a][x],-early,*neg)
                    if all(i>=p for i in req) or p==0:
                        f.add(E[a][x],early,*neg)

def branch(base,d8,miss,s):
    f = X.Formula(base)
    for h in range(s): f.add(d8[2*h],d8[2*h+1])
    # s earlier pairs consume at least s units of total blue excess;
    # every unfilled peel slot costs another two units.
    f.add(-miss[(18-s)//2+1])
    for v in (2*s,2*s+1):
        f.add(-d8[v])
        projected_ranks(f,v)
    return f

def run(work,order,seconds):
    base,d8 = X.global_formula()
    miss = peel(base)
    num8 = base.prefixes(d8,19)[-1]
    for m in range(10):
        base.add(-miss[m],-num8[19-2*m])
    print("two-rank projection: viable cut profiles",len(tab),
          "no-cut minimum prefix counts",tab[0,0],
          "peel slots", [37,36,35,34],flush=True)
    for s in order:
        f = branch(base,d8,miss,s)
        time0 = monotonic()
        with Glucose4(bootstrap_with=f.c,with_proof=True) as sol:
            sol.set_phases([E[a][b] if b-a>=5 else -E[a][b] for a,b in pairs])
            timer = Timer(seconds,sol.interrupt)
            timer.start()
            try: ans = sol.solve_limited(expect_interrupt=True)
            finally: timer.cancel(); timer.join()
            print("branch",s+1,"anchors",(2*s+1,2*s+2),"answer",ans,
                  "miss budget",(18-s)//2,"conflicts",sol.accum_stats()["conflicts"],
                  "seconds",round(monotonic()-time0,2),flush=True)
            if ans is True:
                positive = set(x for x in sol.get_model() if x>0)
                mask = sum(1<<i for i in range(len(pairs)) if i+1 in positive)
                counts = X.count_mask(mask)
                print("independent counts",counts,"out of",comb(N,8),comb(N,6),flush=True)
                assert counts == (0,0)
                print("VERIFIED red edges",mask.bit_count(),"red mask",format(mask,"x"),flush=True)
                return
            if ans is False:
                path = work/("p2-%02d.drat.gz"%s)
                with gzip.open(path,"wt",compresslevel=1) as fd:
                    fd.writelines(t+"\n" for t in sol.get_proof())
                print("trace saved for checking",path.name,flush=True)
'''
module = work / "strengthened.py"
module.write_text(source)
import strengthened
strengthened.run(work,[18,17,16,15,0],49)
```
