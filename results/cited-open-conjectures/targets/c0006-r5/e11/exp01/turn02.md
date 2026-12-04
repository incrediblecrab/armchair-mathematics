```python
from pathlib import Path
import sys, time
work = Path("mc7-cut-3uoxrmxz").resolve()
sys.path.insert(0,str(work))
src = r'''
from cut import Instance, ROOT, try_one, count_direct, save_rup
from pysat.card import CardEnc, EncType
from itertools import combinations

class Shuffle(Instance):
    # Shape (b,a): b matched predecessors, the omitted vertex, a matched
    # successors. Keeping all six omitted vertices and trimming any ends
    # preserves the cover rule, so an UNSAT shape excludes its extensions.
    def __init__(self,shapes):
        shapes=list(shapes)+[(0,0)]*(6-len(shapes))
        assert len(shapes)==6
        shapes.sort(reverse=True)
        self.shapes=shapes
        n=6+sum(b+a for b,a in shapes)
        c=4+sum(b for b,a in shapes)
        super().__init__(n,c)
        p,cl=self.pool,self.cl
        slots={i:[] for i in range(1,n+1)}
        marked={i:[] for i in slots}
        def one(lits):
            cl.append(list(lits))
            if len(lits)<=6:
                cl.extend([[-x,-y] for x,y in combinations(lits,2)])
            else:
                cl.extend(CardEnc.atmost(lits,bound=1,vpool=p,
                                         encoding=EncType.seqcounter).clauses)
        def precede(X,Y,edge):
            for i,x in X.items():
                cl.append([-x]+[y for j,y in Y.items() if j>i])
                if edge:
                    for j,y in Y.items():
                        if i<j: cl.append([-x,-y,self.e[i,j]])
            for j,y in Y.items():
                cl.append([-y]+[x for i,x in X.items() if i<j])
        last={}
        for t,(b,a) in enumerate(shapes):
            chain=[]
            for h in range(-b,a+1):
                if h<0: lo,hi=b+h+1,c+h
                elif h>0: lo,hi=c+h,n-a+h
                else: lo,hi=b+1,n-a
                X={i:p.id(("slot",t,h,i)) for i in range(lo,hi+1)}
                one(list(X.values()))
                for i,x in X.items():
                    slots[i].append(x)
                    if h==0:
                        marked[i].append(x)
                        cl.append([-x,self.q[i]])
                    else:
                        cl.append([-x,-self.q[i]])
                if h==0:
                    if (b,a) in last: precede(last[b,a],X,False)
                    last[b,a]=X
                if chain: precede(chain[-1],X,True)
                chain.append(X)
            # Every length-six subpath already prescribes a blue edge.
            for X,Y in zip(chain,chain[6:]):
                for i,x in X.items():
                    for j,y in Y.items():
                        if i<j: cl.append([-x,-y,-self.e[i,j]])
        for i in slots:
            one(slots[i])
            cl.append([-self.q[i]]+marked[i])

def tag(shape):
    return "sh_"+"_".join("%d-%d"%x for x in sorted(shape,reverse=True) if x!=(0,0))

def probe(shape,budget):
    from pysat.solvers import Glucose4
    import time
    name=tag(shape)
    if (ROOT/(name+".drup.gz")).exists(): return "checked"
    ins=Shuffle(shape)
    t=time.monotonic()
    with Glucose4(bootstrap_with=ins.cl,with_proof=True) as sol:
        sol.conf_budget(budget)
        ans=sol.solve_limited()
        conf=sol.accum_stats()["conflicts"]
        if ans is False:
            steps=save_rup(ins.cl,sol.get_proof(),name)
            result="UNSAT RUP="+str(steps)
        elif ans is True:
            pos={x for x in sol.get_model() if x>0}
            red=[ij for ij,v in ins.e.items() if v in pos]
            counts=count_direct(ins.n,red)
            assert counts[1:]==(0,0)
            result="SAT direct="+str(counts)
        else: result="UNKNOWN"
    print(shape, "c/n",ins.c,ins.n,result,"conflicts",conf,"secs",round(time.monotonic()-t,2),flush=True)
    return result
'''
(work/"shuffle.py").write_text(src)
from shuffle import probe
start=time.monotonic()
for t in [10,11,12,9,8,7]:
    for shape in [[(0,t)],[(t,0)]]:
        probe(shape,24000)
for a,b in [(6,6),(7,6),(7,7),(8,6),(8,5),(8,7),(9,5),(9,6)]:
    for shape in [[(0,a),(0,b)],[(a,0),(b,0)]]:
        if time.monotonic()-start<225: probe(shape,20000)
```

