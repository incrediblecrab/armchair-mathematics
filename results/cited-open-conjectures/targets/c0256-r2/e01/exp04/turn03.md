```python
from itertools import combinations_with_replacement
from multiprocessing import Process
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Test necessary projections of a *first* counterexample in the same family.
# Write N=4M, with u odd elements, v elements 2 mod 4, B=(A intersect 4Z)/4.
# Counting (x,2x,3x) for odd x gives u+v <= 2M; one level down gives
# v+|B_odd| <= M. Proposition 2 gives u <= floor((4M-1)/3).
# Thus |B| >= M/2+1 and |B_even| >= target-floor((4M-1)/3)-M.
# B has just six interval rows. Its even section has just three.
# Also u>5N/16 by minimality (the scaled even section belongs to F24).
# If even x and 2x are present, odd elements avoid three consecutive
# occupied positions on every cycle of +x, so their density is at most
# floor(2*ord(x)/3)/ord(x). This excludes all such pairs of order <=16.

def run(N,d):
    M=N//4
    H=N//d
    q=24//d
    target=5*N//8+1
    maxu=(N-1)//3
    pool=IDPool(start_from=H+1)
    S=Solver(name="cadical195")
    S.add_clause([-1])
    def at(v,k):
        if k<=0:
            return
        if k>len(v):
            S.add_clause([])
            return
        S.append_formula(CardEnc.atleast(v,bound=k,vpool=pool,
                                         encoding=EncType.totalizer).clauses)
    def section(step,k):
        at([x+1 for x in range(0,H,step)],k)
    if d<=2:
        section(2//d,target-maxu)
    if d<=4:
        section(4//d,M//2+1)
    section(8//d,target-maxu-M)
    if d==1:
        section(1,target)
        at([x+1 for x in range(1,H,2)],5*N//16+1)
        at([-(x+1) for x in range(1,H,2)],N//2-maxu)
    for r in range(q):
        row=list(range(r+1,H+1,q))
        if not row:
            continue
        p=row[0]
        for j in range(1,len(row)-1):
            S.add_clause([-p,row[j],-row[j+1]])
            t=pool.id()
            S.append_formula([[-p,t],[-row[j],t],[-t,p,row[j]]])
            p=t
    for x in range(1,H):
        if d*x%2==0 and H//(x&-x)<=16:
            S.add_clause([-x-1,-((2*x)%H)-1])

    # In a contiguous row, the first and last required entries force all
    # entries between them. Use only these extremes in each cube clause.
    seen=set()
    def add(x,y,z):
        g=(x,y,z,(x+y)%H,(x+z)%H,(y+z)%H,(x+y+z)%H)
        if 0 in g:
            return
        by={}
        for a in g:
            r=a%q
            if r in by:
                l,h=by[r]
                by[r]=min(l,a),max(h,a)
            else:
                by[r]=a,a
        edge=tuple(sorted({a for lh in by.values() for a in lh}))
        if edge not in seen:
            seen.add(edge)
            S.add_clause([-a-1 for a in edge])
    for x in range(1,H):
        for y in range(1,H):
            add(x,x,y)
    if H<=80:
        for t in combinations_with_replacement(range(1,H),3):
            add(*t)
    it=0
    full=(1<<H)-1
    while S.solve():
        A={i-1 for i in S.get_model() if 1<=i<=H}
        mask=sum(1<<a for a in A)
        shifts=[((mask>>i)|(mask<<(H-i)))&full for i in range(H)]
        cuts=0
        for x,y in combinations_with_replacement(sorted(A),2):
            s=(x+y)%H
            if s not in A:
                continue
            w=mask&shifts[x]&shifts[y]&shifts[s]&(-(1<<y))
            if w:
                add(x,y,(w&-w).bit_length()-1)
                add(x,y,w.bit_length()-1)
                cuts+=1
                if cuts>=1200:
                    break
        if not cuts:
            ends=[]
            for r in range(q):
                ts=[t for t,a in enumerate(range(r,H,q)) if a in A]
                assert not ts or ts==list(range(ts[0],ts[-1]+1))
                ends.append((ts[0],ts[-1]+1) if ts else (0,0))
            print("SAT",N,"section divisor",d,"size",len(A),
                  "even",sum(a%2==0 for a in A),"cube triples",0,
                  "endpoints",ends,flush=True)
            return
        it+=1
    print("UNSAT",N,"section divisor",d,"q",q,"cube clauses",len(seen),
          "refinements",it,flush=True)
    raise SystemExit(10)

# A hard per-query process limit avoids interrupt-unsafe native SAT calls.
# Only move to the next N once the current N is excluded, to preserve
# the first-counterexample argument for the small-order doubling cuts.
end=monotonic()+274
for N in (256,512,1024,2048,4096):
    excluded=False
    for d,sec in ((8,10),(4,53),(2,66),(1,74)):
        tm=min(sec,end-monotonic())
        if tm<2:
            break
        p=Process(target=run,args=(N,d))
        p.start()
        p.join(tm)
        if p.is_alive():
            p.terminate()
            p.join()
            print("UNKNOWN",N,"section divisor",d,flush=True)
        elif p.exitcode==10:
            print("PARENT EXCLUDED",N,flush=True)
            excluded=True
            break
        elif p.exitcode!=0:
            print("worker failure",p.exitcode,flush=True)
            break
    if not excluded:
        break
```
