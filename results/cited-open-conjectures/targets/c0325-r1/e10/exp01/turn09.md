```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb
from pysat.formula import IDPool
from pysat.solvers import Solver

# Replay both actual owner assignments. Entries in each red row are
# the owners of (i,6) and (i,7), in that order.
models = [
    (791, (4,3,2,1,1), [(1,7),(9,5),(4,10),(5,2),(8,3),(0,6)],
     [((0,5),2),((0,6),0),((0,8),7),((1,4),4),((1,9),7),((2,7),1),
      ((3,4),1),((3,10),5),((1,5,7),5),((2,4,8),5),((2,5,10),4),
      ((2,6,9),2),((3,6,7),6),((1,6,8,10),1),((3,5,8,9),0),
      ((0,4,7,9,10),3)]),
    (874, (4,3,1,1,1,1), [(7,2),(8,9),(3,10),(0,5),(4,1),(6,3)],
     [((0,5),1),((0,6),7),((0,10),4),((1,4),1),((2,4),5),((2,7),3),
      ((3,4),3),((3,9),4),((4,10),0),((1,5,7),5),((1,6,9),0),
      ((1,8,10),3),((2,6,8),4),((3,5,8),0),((2,5,9,10),6),
      ((3,6,7,10),1),((0,4,7,8,9),2)])]

def owner_lines(q, red, blue):
    p=19; points=set(range(20)); lines=[]
    for start,groups in ((0,(6,2)),(8,q)):
        for h in groups:
            lines.append({p,*range(start,start+h)})
            start+=h
    for i,owners in enumerate(red):
        for j,k in zip((6,7),owners):
            lines.append({i,j,8+k})
    for K,i in blue:
        lines.append({i,*(8+k for k in K)})
    for r,b in product(range(8),range(8,19)):
        if not any({r,b}<=L for L in lines):
            lines.append({r,b})
    assert all(sum({i,j}<=L for L in lines)==1 for i,j in combinations(points,2))
    colors=[set([p]),set(range(8)),set(range(8,19))]
    for L in lines:
        c=[len(L&S) for S in colors]
        assert c.count(0)==1 and 1 in c
    assert {k for row in red for k in row}==set(range(11))
    assert {i for K,i in blue}==set(range(8))
    return lines,lines[0],p

def sweep(lines,inf,p):
    cols=[]; grouped=defaultdict(list)
    for L in lines:
        if L==inf: continue
        block=sorted(L-inf)
        if p in L: cols.append(block)
        elif len(block)>=2:
            I=L&inf
            grouped[("marked",min(I)) if I else ("free",tuple(block))].append(block)
    blocks=list(grouped.values())
    g={i:j for j,col in enumerate(cols) for i in col}
    ep={pair:e for e,bs in enumerate(blocks) for block in bs for pair in combinations(block,2)}
    assert len(ep)==sum(g[i]!=g[j] for i,j in combinations(g,2))
    pool=IDPool(); clauses=[]
    def lt(tag,i,j):
        assert i!=j
        return pool.id((tag,i,j)) if i<j else -pool.id((tag,j,i))
    def total(tag,items):
        for i,j,k in combinations(sorted(items),3):
            a,b,c=lt(tag,i,j),lt(tag,j,k),lt(tag,i,k)
            clauses.extend(([-a,-b,c],[a,b,-c]))
    total("event",range(len(blocks))); total("column",range(len(cols)))
    for col in cols: total("y",col)
    made={}
    def sign(e,i,j):
        if i>j: return -sign(e,j,i)
        if g[i]==g[j]: return lt("y",i,j)
        f=ep[i,j]; assert f!=e
        key=(e,i,j)
        if key not in made:
            z=made[key]=pool.id()
            a,b=lt("column",g[i],g[j]),lt("event",f,e)
            clauses.extend(([a,b,-z],[-a,-b,-z],[-a,b,z],[a,-b,z]))
        return made[key]
    for e,bs in enumerate(blocks):
        for L in bs:
            for k in g.keys()-set(L):
                a=sign(e,L[0],k)
                for i in L[1:]:
                    b=sign(e,i,k)
                    clauses.extend(([-a,b],[a,-b]))
    # No order fixed; simultaneous distinct free blocks may be separated
    # infinitesimally without disturbing the contiguity of either one.
    with Solver(name="cadical195",bootstrap_with=clauses) as so:
        return so.solve(),len(blocks),pool.top,len(clauses)

for j,q,r,b in models:
    L,inf,p=owner_lines(q,r,b)
    print("verified all pairs and color counts; fixed cover (0,%d):"%j,
          "sweep feasible/events/variables/clauses",sweep(L,inf,p),flush=True)

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def score(N,h,H):
    if h<2:return 0
    f={2:4,3:3,4:0}.get(h,4*(4-h)) if H else 3-h
    if 2*h<=N+1:return f
    d=N-h;rhs=4*N if H else 3
    lo=f+(4 if H else 1)*h*d-(5 if H else 2)*C(d,2)
    return f-(lo-rhs if d<=(2 if H else 0) or lo>rhs else 0)
def screens(a,b,p,o,q,v):
    hist=Counter()
    for k in p:hist[1,k,0]+=1
    for k in q:hist[1,0,k]+=1
    for k in o:hist[0,k,1]+=1
    for k in v:hist[0,1,k]+=1
    hist[0,1,1]=a*b-sum(o)-sum(v)
    if min(hist.values())<0:return False,None
    for s,i,j,H in product(range(2),range(a+1),range(b+1),range(2)):
        N=s+i+j
        if N<(6 if H else 3):continue
        val=sum(n*C(r,x)*C(a-r,i-x)*C(u,y)*C(b-u,j-y)*score(N,e*s+x+y,H)
            for (e,r,u),n in hist.items() for x in range(min(i,r)+1) for y in range(min(j,u)+1))
        if val<C(a,i)*C(b,j)*(4*N if H else 3):return False,None
    palette={8:((4,0,3),(20,0,9),(2,1,0)),
             9:((4,0,3),(11,0,7),(10,7,0),(7,0,9),(0,127,138),(2,1,0))}
    for w in palette[a]:
        D=w[0]+a*w[1]+b*w[2]
        val=0
        for z,n in hist.items():
            s=sum(x*y for x,y in zip(z,w))
            if n and 3*s>2*D:break
            m=max(y for x,y in zip(z,w) if x)
            val+=n*(s*s-max(0,2*m-s)**2)
        else:
            if 9*val<12*D**2:return True,False
    return True,True

# An owner-independent sweep in affine coordinates. Put p and h=a-2
# red points at infinity. Blue lies on two p-parallel columns. For each
# finite red point the h marked directions consume h DISTINCT blue points:
# each marked line through it has exactly one blue point, by niceness.
# Thus the two finite red points own at most E=2*floor((b-h)/2) blue
# secants between them. There are at most h+E nonvertical blue slopes.
# There are at least u+v-1: the values j_y-i_y strictly increase along
# each full monotone path through the difference table. In the equality
# case every such path gives the entire sorted set of slopes. Exchanging
# the two steps around any elementary square equates the two corresponding
# adjacent ordinate gaps. Hence both columns are arithmetic progressions
# with the same step; normalize their ordinates using a shear and scaling.
passed=Counter()
for a,b,u,v in ((9,10,7,3),(9,10,6,4),(9,10,5,5),(8,11,6,5)):
    h=a-2
    E=2*((b-h)//2)
    assert h+E==u+v-1
    B=[(0,i) for i in range(u)]+[(1,j) for j in range(v)]
    slopes=Counter(j-i for i in range(u) for j in range(v))
    # Each nonmarked direction requires a distinct finite-owned line.
    # Since h+E is attained, each nonmarked slope occurs in only one cell.
    single=sorted(s for s,k in slopes.items() if k==1)
    viable=0; proof=[]
    for missing in combinations(single,E):
        marked=set(slopes)-set(missing)
        assert len(marked)==h
        possible=[]
        for d in missing:
            i0=next(i for i in range(u) if i+d in range(v))
            T=None; trace=[]
            for e in sorted(marked,key=lambda e:(abs(d-e),e)):
                # Red=(t,i0+d*t). It cannot be on a blue column, and
                # precisely one blue point must lie in its e-direction.
                hits=Counter(Fraction(y-i0-e*x,d-e) for x,y in B)
                keep={t for t,k in hits.items() if k==1 and t not in (0,1)}
                T=keep if T is None else T&keep
                trace.append((e,len(T)))
                if not T:break
            possible.append(T)
            proof.append((d,trace))
        if all(possible):viable+=1
    print("two-column sweep",a,b,(u,v),"exceptional slopes required",E,
          "multiplicity-one slopes",single,"owner-coordinate traces",proof,
          "viable marked sets",viable,flush=True)
    assert viable==0
    for p,o in (((h,2),(2,)*(2*h)),((h,1,1),(2,)*(2*h+1)),
                ((h,1,1),(3,)+(2,)*(2*h-2))):
        test=screens(a,b,p,o,(u,v),(2,)*(u*v))
        passed[a,b,test]+=1
        print("  red pencil",p,"off pencil",dict(Counter(o)),"pre-BMY/BMY",test)
print("owner-independent two-column exclusions by prior screen status",dict(passed))
```
