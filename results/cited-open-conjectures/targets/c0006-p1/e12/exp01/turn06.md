```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
from time import monotonic
import numpy as np
from pysat.formula import IDPool
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
N = 25
V = range(N)
E = list(combinations(V,2))
tri = list(combinations(V,3))
walk = (0,7,1,6,2,5,3,4)

# Audit the orientation before using the six projections. With red
# blocks A,B,C in clockwise order (blue inside), the triangle points
# A->B->C->A. Bag i is OUT(i+2) union IN(i+1), not the reverse.
types = [(-1,0)]+[(r,z) for r in range(3) for z in (1,2,3,4)]
def bag(r,h,z):
    return (1 if z==4 else z) if r==h else 0
def star(r,h,z):
    if r==h and z==4: return 3
    if h==(r+1)%3 and z in (1,2,4): return 1
    if h==(r+2)%3 and z in (1,3,4): return 2
    return 0
for r in range(3):
    assert [star(r,(r+i)%3,4) for i in range(3)] == [3,1,2]
print("orientation audit: previous turn interchanged X and Y at both triangle marks;"
      " its all-UNSAT conclusion is invalid",flush=True)

@lru_cache(None)
def paths(n):
    return np.array([tuple(q[t] for t in walk) for q in combinations(range(n),8)],
                    dtype=np.intp).reshape(-1,8)
def good(B):
    p=paths(len(B))
    return not B[p[:,:-1],p[:,1:]].all(axis=1).any()

BW=[]
for t in range(5):
    m=7+t
    for ls in combinations(range(m),t):
        rem=set(range(m))-set(ls)
        for rs in combinations(sorted(rem),t):
            w=np.ones(m,dtype=np.int8)
            w[list(ls)]=2; w[list(rs)]=3
            BWmat=~(((w[:,None]==2)&(w==3))|((w[:,None]==3)&(w==2)))
            if good(BWmat): BW.append(tuple(map(int,w)))

# For a blue neighbour of the centre, enumerate both allowed sides
# of the centre--outsider chord. At a fixed slot give it every red
# link on that side. A forced blue AP8 rules out that side.
SW=[]
for xx in combinations(range(14),7):
    X=set(xx)
    if any(2*sum(j in X for j in range(i))<i for i in range(1,15)): continue
    for cut in range(15):
        order=list(range(cut,14))+list(range(cut))
        B=np.array([[not(min(u,v) in X and max(u,v) not in X)
                     for v in order] for u in order])
        if not good(B): continue
        core=list(range(cut,14))+[14]+list(range(cut))
        cp=core.index(14)
        w=tuple(3 if v==14 else 1 if v in X else 2 for v in core)
        mat=np.array([[u!=14 and v!=14 and
                       not(min(u,v) in X and max(u,v) not in X)
                       for v in core] for u in core],dtype=bool)
        slots=[]
        for j in range(16):
            keep=[v for v in range(16) if v!=j]
            k=cut+j if j<=cp else j-cp-1
            allow=0
            for side,inds in enumerate((range(k),range(k,14))):
                M=np.ones((16,16),dtype=bool)
                M[np.ix_(keep,keep)]=mat
                for i,pos in enumerate(keep):
                    if core[i] in inds: M[pos,j]=M[j,pos]=False
                if good(M): allow |= 1<<side
            slots.append(allow)
        SW.append((w,tuple(slots)))
assert len(SW)==188 and len(BW)==1067

# A genuine 21-vertex positive control has three consecutive blue K7s,
# all joins red, and marked ranks 4,11,18. Check the corrected language,
# including its non-neighbour slots, on its actual three saturated stars.
control=[(h,4 if j==3 else 1) for h in range(3) for j in range(7)]
def matches(labels,w,slots):
    h=0
    for c in labels:
        if c==0:
            if not slots[h]: return False
        else:
            if h>=len(w) or w[h]!=c: return False
            h+=1
    return h==len(w)
for r in range(3):
    b=[bag(r,*t) for t in control]
    assert tuple(x for x in b if x) in BW
    z=[star(r,*t) for t in control]
    assert any(matches(z,w,slots) for w,slots in SW)
print("21-vertex control passed; star words",len(SW),
      "permitted outsider slots",sum(bool(v) for _,s in SW for v in s),
      "of",188*16,flush=True)

P=IDPool()
S=Solver(name="g4")
add=S.add_clause
def one(xs):
    add(xs)
    if len(xs)>20:
        S.append_formula(CardEnc.atmost(xs,1,vpool=P,encoding=EncType.seqcounter).clauses)
    else:
        for i,j in combinations(xs,2): add([-i,-j])
X=[[P.id() for _ in types] for v in V]
for row in X: one(row)
mark=[[X[v][types.index((r,4))] for v in V] for r in range(3)]
for row in mark: one(row)
for r in (0,1):
    for i in V: add([-mark[r][i]]+mark[r+1][i+1:])

def project(r,fun,patterns,L):
    # For each physical prefix h is the number of nonzero tokens so far.
    # A selected word fixes permissible emissions and skips at each h.
    emit=[[P.id() for _ in range(4)] for h in range(L+1)]
    for row in emit:
        for a,b in combinations(row[1:],2): add([-a,-b])
    end=[P.id() for h in range(L+1)]
    selectors=[]
    for w,slots in patterns:
        sel=P.id(); selectors.append(sel)
        for h,c in enumerate(w): add([-sel,emit[h][c]])
        for h in range(len(w),L+1):
            for c in (1,2,3): add([-sel,-emit[h][c]])
        for h in range(len(w)+1):
            if not slots[h]: add([-sel,-emit[h][0]])
        for h in range(L+1):
            if h!=len(w): add([-sel,-end[h]])
    add(selectors)
    labels=[]
    prev=[P.id()]
    add([prev[0]])
    for v in V:
        row=[P.id() for _ in range(4)]
        labels.append(row)
        one(row)
        for t,typ in enumerate(types): add([-X[v][t],row[fun(r,*typ)]])
        nxt=[P.id() for _ in range(min(L,v+1)+1)]
        for h,q in enumerate(prev):
            for c in range(4): add([-q,-row[c],emit[h][c]])
            add([-q,-row[0],nxt[h]])
            add([-q,row[0]]+([nxt[h+1]] if h<L else []))
        prev=nxt
    for h,q in enumerate(prev): add([-q,end[h]])
    return labels

bags=[project(r,bag,[(w,(1,)*(len(w)+1)) for w in BW],11) for r in range(3)]
stars=[project(r,star,SW,15) for r in range(3)]
R=[[0]*N for _ in V]
for a,b in E: R[a][b]=R[b][a]=P.id()
for r in range(3):
    classes=[[P.id() for v in V] for _ in range(2)]
    for idx,cl in enumerate(classes):
        for v in V:
            z=cl[v]; u=bags[r][v][1]; w=bags[r][v][idx+2]
            add([-u,z]);add([-w,z]);add([-z,u,w])
        for i,j in E: add([-cl[i],-cl[j],-R[i][j]])
    side=[P.id() for v in V]
    for i,j in E:
        mid=P.id()
        for v in range(i+1,j): add([-mark[r][v],mid])
        add([-mid]+mark[r][i+1:j])
        e=R[i][j]
        add([-stars[r][i][1],-stars[r][j][2],-mid,-e])
        add([-stars[r][i][2],-stars[r][j][1],mid,-e])
        for x,z,d in ((i,j,mid),(j,i,-mid)):
            for c in (1,2):
                add([-mark[r][x],-stars[r][z][c],e])
                # If x misses the centre, all its red links to star
                # neighbours z must lie on the same side of the chord.
                pre=[-stars[r][x][0],-stars[r][z][c],-e]
                add(pre+[-d,side[x]]);add(pre+[d,-side[x]])
            add([-mark[r][x],-stars[r][z][0],-e])

full=P.id()
for a,b,c,d in combinations(V,4):
    add([-full,-R[a][b],-R[b][c],-R[c][d],-R[a][d]])
prev={(i,j):-R[i][j] for i,j in E}
for t in range(2,8):
    nxt={}
    for f in V:
        line=([(i,f) for i in range(f)] if t%2==0 else
              [(f,j) for j in range(N-1,f,-1)])
        seen=0
        for e in line:
            if seen:
                cl=[-seen,R[e[0]][e[1]]]
                if t==7: add(cl+[-full])
                else:
                    nxt[e]=P.id();add(cl+[nxt[e]])
            if e in prev:
                if not seen: seen=prev[e]
                else:
                    z=P.id();add([-seen,z]);add([-prev[e],z]);seen=z
    prev=nxt

def cert(model):
    pos={x for x in model if x>0}
    red=[[q in pos for q in row] for row in R]
    rc=sum(red[a][b] and red[b][c] and red[c][d] and red[d][a]
           for a,b,c,d in combinations(V,4))
    bc=sum(not(red[a][h] or red[b][h] or red[b][g] or red[c][g] or
               red[c][f] or red[d][f] or red[d][e])
           for a,b,c,d,e,f,g,h in combinations(V,8))
    mask=sum(1<<j for j,(a,b) in enumerate(E) if red[a][b])
    print("red mask lex bit 0 first",hex(mask),"MC4",rc,comb(N,4),
          "standard AP8",bc,comb(N,8),flush=True)
    assert rc==bc==0

def gaps(T):
    a,b,c=T
    return b-a-1,c-b-1,24-c+a
def cube(T):
    return [mark[r][v] for r,v in enumerate(T)]
closed={T for T in tri if sum(min(6,22-g) for g in gaps(T))<14}
for T in closed: add([-x for x in cube(T)])
order=sorted(tri,key=lambda T:(-max(gaps(T)),T))
print("variables",P.top,"clauses",S.nof_clauses(),"setup s",round(monotonic()-start,1),flush=True)
found=False
for activation,stop,budgets in ((-full,90,(160,800,4000)),(full,265,(350,1800,9000,50000))):
    compatible=set()
    for budget in budgets:
        for T in order:
            if monotonic()-start>stop: break
            if T in closed or T in compatible: continue
            S.conf_budget(budget)
            ans=S.solve_limited(assumptions=[activation]+cube(T))
            if ans is False:
                closed.add(T)
                add(([-full] if activation==full else [])+[-x for x in cube(T)])
            elif ans is True:
                if activation==full:
                    print("SAT triangle",[i+1 for i in T],flush=True)
                    cert(S.get_model()); found=True; break
                compatible.add(T)
        print("stage",("projection" if activation<0 else "full"),budget,
              "closed",len(closed),"compatible",len(compatible),
              "unknown",2300-len(closed)-len(compatible),
              "conflicts",S.accum_stats()["conflicts"],"s",round(monotonic()-start,1),flush=True)
        if found or len(closed)+len(compatible)==2300 or monotonic()-start>stop: break
    if found or len(closed)==2300: break
print("closed-triangle mask, lex triples from bit 0",
      hex(sum(1<<i for i,T in enumerate(tri) if T in closed)))
S.delete()
```
