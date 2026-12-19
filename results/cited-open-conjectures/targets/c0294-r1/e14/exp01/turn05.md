```python
from itertools import combinations, permutations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

@lru_cache(None)
def patterns(a,b):
    m=a+b
    r=list(range(1,a))+[0]+list(range(a+1,m))+[a]
    ans=[]
    for p in permutations(range(m)):
        if any(i==j for i,j in enumerate(p)):
            continue
        seen=set()
        parts=[]
        for i in range(m):
            if i not in seen:
                part=[]
                while i not in seen:
                    seen.add(i)
                    part.append(p[i])
                    i=r[p[i]]
                parts.append(part)
        if len(parts)<=2:
            ans.append((p,tuple(parts[0]) if len(parts)==2 else ()))
    return ans

def probe(P,Q):
    start=monotonic()
    n=P+Q
    A=tuple(range(P)); B=tuple(range(P,n))
    succ=A[1:]+A[:1]+B[1:]+B[:1]
    pred=A[-1:]+A[:-1]+B[-1:]+B[:-1]
    def e(i,j): return 1+i*n+j
    def z(i,j): return 1+n*n+min(i,j)*n+max(i,j)
    s=Solver(name="g4")
    add=s.add_clause
    for i,j in combinations(range(n),2):
        a,b,c=e(i,j),e(j,i),z(i,j)
        add([a,b,c]);add([-a,-b]);add([-b,-c]);add([-a,-c])
    for i,j,k in combinations(range(n),3):
        a,b,c=z(i,j),z(j,k),z(i,k)
        add([-a,-b,c]);add([-a,-c,b]);add([-b,-c,a])
    for i in range(n): add([e(i,succ[i])])
    count=[0]*5
    for m in (2,3,4):
        for a in range(1,m):
            b=m-a
            pats=patterns(a,b)
            for U in combinations(A,a):
                lenU=tuple((j-i)%P or P for i,j in zip(U,U[1:]+U[:1]))
                for V in combinations(B,b):
                    lens=lenU+tuple((j-i)%Q or Q for i,j in zip(V,V[1:]+V[:1]))
                    tails=U+V
                    heads=tuple(succ[i] for i in tails)
                    for p,part in pats:
                        if part:
                            h=sum(lens[i] for i in part)
                            if min(h,n-h)>=min(P,Q): continue
                        if any(heads[j]==tails[i] or succ[heads[j]]==tails[i] for i,j in enumerate(p)): continue
                        add([-e(tails[i],heads[j]) for i,j in enumerate(p)])
                        count[m]+=1
    # Mode +: anchor a bad A->B arc at the origins by independent rotations.
    # Mode -: forbid every bad arc in either direction (the neutral case).
    var=2*n*n+1
    mode=var
    reverse=[]
    for X,Y in ((A,B),(B,A)):
        for i in X:
            for j in Y:
                a=e(i,j); b=e(succ[i],pred[j])
                add([mode,-a,-b])
                if X==B:
                    var+=1
                    add([-var,a]);add([-var,b])
                    reverse.append(var)
    add([-mode,e(A[0],B[0])])
    add([-mode,e(succ[A[0]],pred[B[0]])])
    add([-mode]+reverse)
    print("lengths",P,Q,"improving clauses by cut count",count[2:],
          "build sec",round(monotonic()-start,2),flush=True)
    for lit in (mode,-mode):
        s.conf_budget(30000)
        res=s.solve_limited(assumptions=[lit])
        print("  ","both bad" if lit>0 else "neutral",res,
              "conflicts",s.accum_stats()["conflicts"],flush=True)
    s.delete()

for p,q in ((3,3),(3,4),(3,12),(4,7),(6,9),(3,27),(10,10),(10,30),(20,20)):
    probe(p,q)
```
