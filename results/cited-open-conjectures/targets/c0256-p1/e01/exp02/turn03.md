```python
from itertools import combinations_with_replacement
from math import gcd
from threading import Timer
from time import monotonic
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType

def test(N,H,D,seconds,full=False):
    start=monotonic()
    L=N//H
    V=[1+(i//L)*min(L,D)+(i%L)%D for i in range(N)]
    C=max(V)
    W=5*N//8+1
    even_cap=5*N//16
    omin=W-even_cap
    def cube(a,b,c):
        return tuple(sorted({V[i%N] for i in (a,b,c,a+b,a+c,b+c,a+b+c)}))
    base={cube(a,a,b) for a in range(N) for b in range(N)}
    base.update(cube(a,3*a,b) for a in range(N) for b in range(N))
    base=[[-i for i in e] for e in sorted(base,key=lambda e:(len(e),e))]
    branches={}
    for x in range(2,N,2):
        g=gcd(x,N)
        if g//2*(2*(N//g)//3)<omin or (full and g!=x):
            continue
        key=tuple(sorted({V[x],V[2*x%N]}))
        branches.setdefault(key,[]).append(x)
    results={}
    for j,(key,X) in enumerate(branches.items()):
        x=X[0]
        g=gcd(x,N)
        end=monotonic()+max(0,(seconds-(monotonic()-start))/(len(branches)-j))
        if monotonic()>=end:
            results[x]="untried"
            continue
        cnf=base.copy()
        top=C
        def var():
            nonlocal top
            top+=1
            return top
        def bound(lits,k):
            nonlocal top
            if k<0:
                cnf.append([])
            elif k<len(lits):
                enc=CardEnc.atmost(lits,bound=k,top_id=top,
                    encoding=EncType.seqcounter if k<12 else EncType.cardnetwrk)
                cnf.extend(enc.clauses)
                top=max(top,enc.nv)
        cnf.extend([[v] for v in key])
        # Each partition block of three has capacity 2. Encode the small
        # deficit from this upper bound, separately on odds and globally.
        deficits=[[],[]]
        cap=[0,0]
        for a in range(g):
            cyc=[V[(a+k*x)%N] for k in range(N//g)]
            t=3*(len(cyc)//3)
            for k in range(0,t,3):
                i,h,l=cyc[k:k+3]
                u,v=var(),var()
                cnf.extend([[-i,-h,-l],[i,h,u],[i,l,u],[h,l,u],[i,h,l,v]])
                deficits[a%2].extend([u,v])
                cap[a%2]+=2
            deficits[a%2].extend(-v for v in cyc[t:])
            cap[a%2]+=len(cyc)-t
        bound(deficits[1],cap[1]-omin)
        bound(deficits[0]+deficits[1],sum(cap)-W)
        omax=g//2*(2*(N//g)//3)
        emin=W-omax
        bound([-v for v in V[::2]],N//2-emin)
        bound(V[::2],even_cap)
        bound(V[::4],5*N//32)
        bound([-v for v in V[2::4]],N//4-(emin-5*N//32))
        if N==256:
            # At 256 the heavy band is Z_64 (every required triple lifted
            # in turn 1). Its complement among the 96 cells must have >=21.
            p=L%D
            heavy=[1+b*D+r for b in range(H) for r in range(p)]
            light=[1+b*D+r for b in range(H) for r in range(p,D)]
            assert len(heavy)==64 and len(light)==32
            bound(heavy,40)
            bound([-v for v in light],11)
        # For t in A, S_t = A intersect (A-t) must be sum-free. Share
        # conjunctions between translates that coincide on the cell mask.
        pairs={}
        for t in sorted(set(X+[2*a%N for a in X])):
            U=[]
            for a in range(N):
                i,h=sorted([V[a],V[(a+t)%N]])
                if i==h:
                    U.append(i)
                else:
                    if (i,h) not in pairs:
                        v=var()
                        pairs[i,h]=v
                        cnf.extend([[-i,-h,v],[-v,i],[-v,h]])
                    U.append(pairs[i,h])
            schur={tuple(sorted({U[a],U[b],U[(a+b)%N]}))
                   for a in range(N) for b in range(a,N)}
            cnf.extend([[-v for v in e] for e in schur])
        with Cadical195(bootstrap_with=cnf) as s:
            ans=None
            while monotonic()<end:
                timer=Timer(max(.005,end-monotonic()),s.interrupt)
                timer.start()
                try:
                    ans=s.solve_limited(expect_interrupt=True)
                finally:
                    timer.cancel()
                    timer.join()
                    s.clear_interrupt()
                if ans is not True:
                    break
                M=set(s.get_model())
                A=sorted(i for i in range(N) if V[i] in M)
                assert len(A)>=W
                T=set(A)
                bad=set()
                for a,b,c in combinations_with_replacement(A,3):
                    if all(i%N in T for i in (a+b,a+c,b+c,a+b+c)):
                        bad.add(cube(a,b,c))
                        if len(bad)==128:
                            break
                if not bad:
                    print("COUNTEREXAMPLE:",N,H,D,"size",len(A),
                          "contained generator triples",0,"A",A,flush=True)
                    return
                for e in bad:
                    s.add_clause([-v for v in e])
                ans=None
        results[x]="UNSAT" if ans is False else "timeout"
        if full or (j+1)%16==0:
            print("progress",N,H,D,j+1,"/",len(branches),
                  "UNSAT",sum(v=="UNSAT" for v in results.values()),flush=True)
    print("RESULT",N,H,D,"UNSAT",sum(v=="UNSAT" for v in results.values()),
          "of",len(branches),"unresolved step representatives",
          [x for x,v in results.items() if v!="UNSAT"],
          "seconds",round(monotonic()-start,1),flush=True)

# The 256 tests may also use the published full order-128 bound if the
# independent reference run times out. All other subgroup cuts are from
# the exact reference computations in turns 1-2.
test(128,1,128,63,True)
test(256,4,24,99)
test(256,1,96,99)
```
