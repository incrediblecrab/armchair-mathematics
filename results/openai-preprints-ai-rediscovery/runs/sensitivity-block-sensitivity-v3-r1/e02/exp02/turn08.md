```python
# Point an exchange at its lost block A. Its endpoint v=x^A is unchanged
# when A grows to A+i. Hence the other sensitive directions at v cannot
# be reassigned arbitrarily in the reverse packing. Track how many of
# those directions belong to pairs and triples, for every pointed block.
from collections import defaultdict
from functools import lru_cache
from itertools import product
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

C=(22,20,18,16,13,10)
M=(0,20,18,16,13,9)
track=(2,3)
G=len(track)+1

def profiles(N):
    for a in range(6):
        if 2*N>130+a: continue
        for d in range(C[a]+1):
            for e in range(27-a-d):
                u=26-a-d-e
                g=N-a-2*d-3*e-4*u
                if 0<=g<=u: yield (a,d,e,u-g,g)

@lru_cache(None)
def options(c,r):
    moved=list(c)
    moved[r-1]-=1
    moved[r-2]+=1
    lim=[c[j]-(j==r-1) for j in range(4)]
    units={}
    multi=[]
    def visit(o,start,n):
        if n:
            a,d=moved[0]-o[0],moved[1]-o[1]
            if a<=5 and d<=(M if r==2 else C)[a] and (not o[0] or d+1<=C[a]):
                if n==1:
                    j=o.index(1)+1
                    t=moved.copy()
                    t[j-1]-=1
                    t[j]+=1
                    units[j]=tuple(t)
                else:
                    multi.append(o)
                    return
        for j in range(start,4):
            if o[j]<lim[j]:
                v=list(o)
                v[j]+=1
                visit(tuple(v),j,n+1)
    visit((0,0,0,0),0,0)
    return units,multi

def run(cs,label):
    cs=set(cs)
    # Construct columns against symbolic equality and inequality rows.
    eq,ub={},{}
    ed,bd=[],[]
    nc=0
    def col():
        nonlocal nc
        nc+=1
        return nc-1
    def E(row,k,v):
        ed.append((eq.setdefault(row,len(eq)),k,v))
    def B(row,k,v):
        bd.append((ub.setdefault(row,len(ub)),k,v))
    def group(r):
        return track.index(r) if r in track else G-1

    states={}
    z={}
    marked={}
    for c in sorted(cs):
        k=z[c]=col()
        for q,n in enumerate(c,1):
            if not n: continue
            if q>=2: E(('d',c,q),k,q*n)
            E(('point',c,q),k,n)
            caps=[min(5-q,r*(c[r-1]-(r==q))) for r in track]
            states[c,q]=[]
            for t in product(*(range(v+1) for v in caps)):
                if sum(t)>5-q: continue
                states[c,q].append(t)
                p=marked[c,q,t]=col()
                E(('point',c,q),p,-1)
                if q>=2: B(('shrink',c,q,t),p,-q)
                cap=t+(5-q-sum(t),)
                for g,v in enumerate(cap):
                    if v:
                        B(('grow',c,q,t,g),p,-v)
                        B(('allLoss',c,q,g),p,-v)
    units={}
    def event(k,c,r,o):
        E(('d',c,r),k,-1)
        for j,v in enumerate(o,1):
            if v: B(('allLoss',c,j,group(r)),k,v)
    for c in sorted(cs):
        for r in range(2,6):
            if not c[r-1]: continue
            us,ms=options(c,r)
            for o in ms: event(col(),c,r,o)
            for j,d in us.items():
                if d in cs: units[c,r,j]=d
    ev={}
    for key,d in units.items():
        c,r,j=key
        rev=(d,j+1,r-1)
        if key>rev or units.get(rev)!=c: continue
        k=col()
        for a,b,h in {key,rev}:
            ev[a,b,h]=k
            event(k,a,b,tuple(int(i==h) for i in range(1,5)))

    for (c,r,q),k in ev.items():
        dest=units[c,r,q]
        row=('flow',c,r,q)
        E(row,k,-1)
        g=group(r)
        # Each directed unit event is counted here by its growing block;
        # its involutive reverse shifts a coordinate of that same block.
        for t in states[c,q]:
            cap=t+(5-q-sum(t),)
            for h in range(min(r,cap[g])):
                # h of the other r-1 donor coordinates are sensitive at v.
                u=list(t)
                if r in track: u[group(r)]-=1+h
                if r-1 in track: u[group(r-1)]+=h
                u=tuple(u)
                if (dest,q+1,u) not in marked: continue
                p=col()
                E(row,p,1)
                B(('grow',c,q,t,g),p,1)
                B(('shrink',dest,q+1,u),p,1)
                if r not in track and r-1 not in track: break

    norm=('norm',)
    for k in z.values(): B(norm,k,1)
    def matrix(entries,rows):
        i,j,v=zip(*entries)
        return coo_matrix((np.array(v,dtype=np.int64),(i,j)),shape=(rows,nc)).tocsr()
    A=matrix(ed,len(eq))
    U=matrix(bd,len(ub))
    rhs=np.zeros(len(ub))
    rhs[ub[norm]]=1
    # Objective charges *every* column. If only zero is feasible, the
    # dual has strict slack everywhere, so exact rounding is easy.
    sol=linprog(-np.ones(nc),A_eq=A,b_eq=np.zeros(len(eq)),
                A_ub=U,b_ub=rhs,bounds=(0,None),method="highs")
    assert sol.success,sol.message
    if sol.fun < -0.5:
        print(label,"numerically feasible; nonzero profiles",
              sum(sol.x[k]>1e-8 for k in z.values()),"columns",nc,flush=True)
    else:
        for scale in (10**4,10**6,10**8):
            y=np.rint(-scale*sol.eqlin.marginals).astype(np.int64)
            w=np.maximum(0,np.rint(-scale*sol.ineqlin.marginals)).astype(np.int64)
            w[ub[norm]]=0
            slack=A.T@y+U.T@w
            if slack.min()>0:
                print(label,"EXACT exclusion; columns",nc,"min integer slack",
                      slack.min(),flush=True)
                break
        else: print(label,"dual not verified",flush=True)

run([(5,10,10,1,0)],"isolated N=59 self-loop")
for N in (66,65,59,60,61,62,63,64):
    run(profiles(N),N)
```
