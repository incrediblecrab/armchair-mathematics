```python
from pathlib import Path
from time import monotonic
print("Previous module persisted:", Path("gx47v2.py").is_file(), flush=True)
src = r'''
from itertools import product, combinations
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def build47(a, even=False):
    cs=[]
    nv=0
    def var():
        nonlocal nv
        nv+=1
        return nv
    def imply(lhs,rhs):
        cs.append([-v for v in lhs]+[rhs])
    heavy=[[var() for k in range(7)] for i in range(9)]
    extra=[[var() for d in range(3)] for i in range(9)]
    labels=[[var() for t in range(4)] for i in range(9)]
    for i in range(9):
        h,e,b=heavy[i],extra[i],labels[i]
        for j in range(6): imply([h[j+1]],h[j])
        for v in e: imply([v],h[0])
        cs.append([-h[6]]+[-v for v in e])
        cs.append(b)
        for u,v in combinations(b,2): cs.append([-u,-v])
        if i in (0,1,3,5): cs.append([b[0]])
    cs.append([heavy[2][0]])
    enc=CardEnc.atleast(sum(heavy,[])+sum(extra,[]),47,top_id=nv,encoding=EncType.cardnetwrk)
    nv=enc.nv
    cs+=enc.clauses
    # A state is (selected length, x sum mod 8, XOR). For an empty
    # selection the implication's antecedent is empty (literal None).
    def site(i,x):
        h,e,b=heavy[i],extra[i],labels[i]
        states={(0,0,0):None}
        for k in range(1,10):
            if even and k%2: continue
            for mask in range(8):
                r=k-mask.bit_count()
                if not 0<=r<=7: continue
                lhs=[e[j] for j in range(3) if mask>>j&1]
                if r: lhs.append(h[r-1])
                delta=0
                for d in range(1,4):
                    if mask>>(d-1)&1: delta^=d
                ts=(range(4) if i not in (0,1,3,5) and k%2 else (0,))
                for t in ts:
                    key=(k,k*x%8,delta^t)
                    if key not in states: states[key]=var()
                    imply(lhs+([b[t]] if k%2 and i not in (0,1,3,5) else []),states[key])
        if (8,0,0) in states: cs.append([-states[8,0,0]])
        return states
    def merge(s1,s2,plane=False):
        result={}
        for (l,x,t),p in s1.items():
            for (m,y,u),q in s2.items():
                k=l+m
                if k>24 or (plane and k%8): continue
                key=(k,(x+y)%8,t^u)
                if plane: key+=(m%8,)
                if not k:
                    result[key]=None
                    continue
                if key not in result: result[key]=var()
                imply([v for v in (p,q) if v is not None],result[key])
        return result
    ss=[site(i,x) for i,x in enumerate((0,1,a,0,1,0,1,0,1))]
    lines=[merge(merge(ss[0],ss[1]),ss[2])]
    lines += [merge(ss[i],ss[i+1]) for i in (3,5,7)]
    for line in lines: cs.append([-line[8,0,0]])
    p0,p1=merge(lines[0],lines[1],True),merge(lines[2],lines[3],True)
    for (l,x,t,y),v in p0.items():
        for L in (8,24):
            key=(L-l,(-x)%8,t,(-y)%8)
            if key in p1:
                cs.append([-j for j in (v,p1[key]) if j is not None])
    return cs,(heavy,extra,labels)

def model47(model,variables):
    yes=set(model)
    H,E,B=variables
    out=[]
    for h,e,b in zip(H,E,B):
        t=next(j for j,v in enumerate(b) if v in yes)
        counts=[0]*4
        counts[t]=sum(v in yes for v in h)
        for d,v in enumerate(e,1):
            if v in yes: counts[t^d]+=1
        out.append(tuple(counts))
    return out
'''
Path("gx47reach.py").write_text(src)
exec(src)
for even in (True,False):
    for a in (2,3,4):
        cs,vs=build47(a,even)
        start=monotonic()
        with Solver(name='cadical195',bootstrap_with=cs) as sl:
            sl.conf_budget(3000)
            res=sl.solve_limited()
            print("even-only" if even else "all lengths",a,len(cs),res,
                  sl.accum_stats()["conflicts"],round(monotonic()-start,2),flush=True)
            if res: print("model",model47(sl.get_model(),vs),flush=True)
```
