```python
from itertools import combinations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

def v(r,i): return 9*r+i%9
F=[]
for i in range(9):
    u,w,m=v(0,i),v(0,i+1),v(1,i)
    for s in range(2):
        p,q=v(2+s,i),v(2+s,i+1)
        F.extend(tuple(sorted(f)) for f in
                 ((u,m,p),(w,q,m),(36+s,p,q),(m,q,p)))
idx={f:i for i,f in enumerate(F)}
D=[{j for j,g in enumerate(F) if len(set(f)&set(g))==2} for f in F]
A=[{w for f in F if u in f for w in f if w!=u} for u in range(38)]
P=[]
for h,d,s in product(range(9),(1,-1),range(2)):
    p=[v(r^s if r>=2 else r,h+d*i-(r==1 and d<0))
       for r in range(4) for i in range(9)]+[36+s,37-s]
    P.append([idx[tuple(sorted(p[u] for u in f))] for f in F])
rep=[min(p[i] for p in P) for i in range(72)]
rem={i for i in range(72) if rep[i]==0}
sizes=[]
while rem:
    part={rem.pop()}
    wave=part
    while wave:
        wave=set.union(*(D[i] for i in wave))&rem
        rem-=wave
        part|=wave
    sizes.append(len(part))
print("one-small six-face case: dual component sizes of surviving anchor type",
      sorted(sizes),"required size 5",flush=True)
assert max(sizes)<5

# For eight odd faces, a=16, connect the seed H by restoring bridges if
# necessary. Unit edge cover bound gives m_G>=54. Euler and odd-face excess
# give m_G<=2*n_G-4-5*8/2, so R=1. All seed face regions are connected in
# the triangulation dual. At most two have size <7; those have size 5 and
# meet opposite sides of the stretch when there are two. Pick connected
# subpatches of size 5 or 7. A pairing of the patches by host vertex paths
# of total vertex cost <=5 disproves alpha(H)<=16, regardless of the
# completion of the patches into faces. Test this necessary condition.
def matchings(t):
    if not t:
        yield ()
        return
    for j in range(1,len(t)):
        for q in matchings(t[1:j]+t[j+1:]):
            yield ((t[0],t[j]),)+q

def run(small,anchor,sec):
    pool=IDPool()
    s=Solver(name="cadical195")
    new=pool.id
    add=s.add_clause
    def card(xs,k,equal=False):
        enc=CardEnc.equals if equal else CardEnc.atmost
        s.append_formula(enc(xs,bound=k,vpool=pool,
                             encoding=EncType.seqcounter).clauses)
    cell=[[new() for f in F] for i in range(8)]
    center=[[new() for f in F] for i in range(8)]
    foot=[[new() for u in A] for i in range(8)]
    patches=[5]*small+[7]*(8-small)
    for f in range(72): card([c[f] for c in cell],1)
    for i,k in enumerate(patches):
        c=cell[i]
        card(c,k,True)
        card(center[i],1,True)
        # A tree on 5 or 7 vertices has a center of radius <=2 or <=3.
        # Reachability from a selected center certifies connectivity.
        prev=center[i]
        for j in range(72): add([-prev[j],c[j]])
        for h in range(k//2):
            nxt=c if h+1==k//2 else [new() for f in F]
            for j in range(72):
                if nxt is not c: add([-nxt[j],c[j]])
                add([-nxt[j],prev[j]]+[prev[z] for z in D[j]])
            prev=nxt
        for u in range(38):
            js=[c[j] for j,f in enumerate(F) if u in f]
            for x in js: add([-x,foot[i][u]])
            add([-foot[i][u]]+js)
    # Symmetry only permutes interchangeable patch labels or transports a
    # marked host triangle/edge to its orbit representative.
    fixed=0
    if small:
        for i,j in enumerate(anchor):
            add([cell[i][j]])
        fixed=small
    else:
        add([cell[0][anchor[0]]])
        fixed=1
    for i in range(fixed+1,8):
        for j in range(72):
            add([-center[i][j]]+center[i-1][:j])
    near={}
    for i,j in combinations(range(8),2):
        for h in (1,2,3):
            near[i,j,h]=new()
        for u in range(38):
            S={u}
            for h in (1,2,3):
                for w in S:
                    add([-foot[i][u],-foot[j][w],near[i,j,h]])
                S=set.union(*(A[w] for w in S))|S
        for h in (1,2): add([-near[i,j,h],near[i,j,h+1]])
    for q in matchings(tuple(range(8))):
        for e in q:
            add([-near[i,j,1+((i,j)==e)] for i,j in q])
    # A single host vertex can merge four odd regions. If the remaining
    # four pair off at cost <=4 we again have a five-vertex transversal.
    four={}
    for J in combinations(range(8),4):
        z=four[J]=new()
        for u in range(38):
            add([z]+[-foot[i][u] for i in J])
        K=tuple(sorted(set(range(8))-set(J)))
        for (i,j),(i2,j2) in matchings(K):
            for h in (1,2,3):
                add([-z,-near[i,j,h],-near[i2,j2,4-h]])
    # Additional connected covers found in a SAT model generate universally
    # valid clauses, not assignment-blocking clauses.
    conn=[{1<<u for u in range(38)}]
    for k in range(2,6):
        nxt=set()
        for m in conn[-1]:
            for u in range(38):
                if m>>u&1:
                    for w in A[u]:
                        if not m>>w&1: nxt.add(m|1<<w)
        conn.append(nxt)
    start=monotonic()
    models=learned=0
    while monotonic()-start<sec:
        s.conf_budget(3000)
        res=s.solve_limited()
        if res is None: continue
        if not res:
            print("8 regions",small,anchor,"UNSAT","models",models,"cuts",learned,
                  flush=True)
            s.delete()
            return
        M=set(s.get_model())
        chosen=[tuple(j for j,x in enumerate(c) if x in M) for c in cell]
        fp=[sum(1<<u for u,x in enumerate(row) if x in M) for row in foot]
        # dp[S]: cheapest partition of S into even groups each touched by
        # one connected deletion set. Record an explicit witness for the cut.
        opts={}
        for cost,layer in enumerate(conn,1):
            for m in layer:
                J=sum(1<<i for i,b in enumerate(fp) if m&b)
                sub=J
                while sub:
                    if not sub.bit_count()%2 and sub not in opts:
                        opts[sub]=(cost,m)
                    sub=(sub-1)&J
        dp={0:(0,())}
        for mask in range(1,256):
            if mask.bit_count()%2: continue
            best=(99,())
            j=mask
            while j:
                if j in opts and (mask^j) in dp:
                    h,m=opts[j]
                    x,path=dp[mask^j]
                    if h+x<best[0]: best=(h+x,path+((m,j),))
                j=(j-1)&mask
            dp[mask]=best
        models+=1
        if dp[255][0]>5:
            print("8 regions",small,anchor,"surviving necessary-condition model",
                  chosen,"NOT a graph witness",flush=True)
            s.delete()
            return
        lits=[]
        for m,J in dp[255][1]:
            for i,b in enumerate(fp):
                if J>>i&1:
                    w=(m&b)&-(m&b)
                    lits.append(-foot[i][w.bit_length()-1])
        add(lits)
        learned+=1
    print("8 regions",small,anchor,"open","models",models,"cuts",learned,
          "conflicts",s.accum_stats()['conflicts'],flush=True)
    s.delete()

pairs=sorted({min(tuple(sorted((p[i],p[j]))) for p in P)
              for i in range(72) for j in D[i]})
for e in pairs: run(2,e,19)
for h in sorted(set(rep)): run(1,(h,),19)
for h in sorted(set(rep)): run(0,(h,),19)
```
