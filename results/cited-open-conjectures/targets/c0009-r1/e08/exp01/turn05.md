```python
from itertools import combinations, permutations
from time import monotonic
from threading import Timer
from hashlib import sha256
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver, Minisat22
import hashlib, tempfile

start = monotonic()
n = 22
V = range(n)
pairs = list(combinations(V, 2))
p, f = IDPool(), CNF()
E = {e:p.id() for e in pairs}
def edge(i,j):
    return E[min(i,j),max(i,j)]
def add(*c):
    f.append(list(c))
def atmost(xs,b):
    if len(xs)>b:
        f.extend(CardEnc.atmost(xs,bound=b,vpool=p,encoding=EncType.seqcounter).clauses)

for i,j,h in combinations(V,3):
    add(-E[i,j],-E[i,h],-E[j,h])
for i in V:
    atmost([edge(i,j) for j in V if i!=j],9)

# Only saturation at the root is needed. A SAT model can be
# saturated completely before the independent witness recount.
for i in range(1,n):
    ws=[]
    for h in range(1,n):
        if h!=i:
            w=p.id()
            ws.append(w)
            add(-w,E[0,h])
            add(-w,edge(h,i))
    add(E[0,i],*ws)

# For each cut c the possible tips on each side form a nested family.
# L[k,i,c]: a k-prefix ends at i<c from a preceding vertex >=c.
# H[k,c,j]: a k-prefix ends at j>=c from a preceding vertex <c.
L,H={},{}
for k in range(2,11):
    for i,j in pairs:
        for d,A in ((0,L),(1,H)):
            c=j if d==0 else i+1
            same,other=(i,n-c) if d==0 else (n-1-j,c)
            if same<(k-1)//2 or other<k//2:
                continue
            key=(k,i,c) if d==0 else (k,c,j)
            out=[]
            if k<10:
                z=p.id()
                A[key]=z
                out=[z]
                if k>2:
                    add(-z,A[(k-1,*key[1:])])
            if k==2:
                add(E[i,j],*out)
            else:
                prev=H.get((k-1,i,j)) if d==0 else L.get((k-1,i,j+1))
                if prev:
                    add(E[i,j],-prev,*out)
for A in (L,H):
    for (k,a,b),z in A.items():
        prev=A.get((k,a,b+1)) if A is L else A.get((k,a-1,b))
        if prev:
            add(-prev,z)

bounds={2:3,3:5,4:8,5:10,6:13,7:15}
# For a fixed cut, a red (11-k)-path on the k-tips on one side,
# starting at its outermost tip toward the cut, completes a P10.
for c in range(1,n):
    for d,A,vs in ((0,L,list(range(c))),(1,H,list(range(n-1,c-1,-1)))):
        for k in range(2,10):
            ts=[(v,A[(k,v,c) if d==0 else (k,c,v)]) for v in vs
                if ((k,v,c) if d==0 else (k,c,v)) in A]
            t=11-k
            if t in bounds:
                atmost([z for v,z in ts],bounds[t]-1)
            if t<=4:
                order=[h//2 if h%2==0 else t-1-h//2 for h in range(t)]
                for s in combinations(ts,t):
                    add(*[-z for v,z in s],
                        *[edge(s[a][0],s[b][0]) for a,b in zip(order,order[1:])])

# Generate long-prefix lower bounds from each red clique N_B(w).
# All its available vertices on opposite sides of the cut can be
# alternated in decreasing span, ending at a designated blue neighbor.
def thresholds(xs,cap):
    rows=[{}]
    for x in xs:
        prev=rows[-1]
        cur={}
        for h in range(1,min(cap,len(rows))+1):
            z=p.id()
            cur[h]=z
            if h in prev:
                add(-prev[h],z)
            add(-x,*([-prev[h-1]] if h>1 else []),z)
        rows.append(cur)
    return rows

for w in V:
    left=[v for v in V if v!=w]
    right=left[::-1]
    lo=thresholds([edge(w,v) for v in left],5)
    hi=thresholds([edge(w,v) for v in right],5)
    below=[lo[sum(v<i for v in left)] for i in range(n+1)]
    above=[hi[sum(v>=i for v in right)] for i in range(n+1)]
    for i,j in pairs:
        for k in range(3,10):
            s,o=(k-1)//2,k//2
            z=L.get((k,i,j))
            if i!=w and z and s in below[i] and o in above[j]:
                add(-edge(i,w),-below[i][s],-above[j][o],z)
            z=H.get((k,i+1,j))
            if j!=w and z and s in above[j+1] and o in below[i+1]:
                add(-edge(j,w),-above[j+1][s],-below[i+1][o],z)

# Inward states joined to the exterior prefix. Additionally, on any
# interval, a blue neighborhood of size t is itself a red t-path in
# both orientations, with its smallest/largest neighbor as the start.
I={}
for span in range(1,n):
    for i in range(n-span):
        j=i+span
        for d in (0,1):
            for k in range(2,min(9,span+1)+1):
                z=p.id()
                I[k,d,i,j]=z
                a,b=(i,j-1) if d==0 else (i+1,j)
                h=I.get((k,d,a,b))
                if h:
                    add(-h,z)
                a,b=(i+1,j) if d==0 else (i,j-1)
                if k==2:
                    add(E[i,j],z)
                else:
                    h=I.get((k-1,1-d,a,b))
                    if h:
                        add(E[i,j],-h,z)
                    add(-z,I[k-1,d,i,j])
                h=L.get((11-k,i,j+1)) if d==0 else H.get((11-k,i,j))
                if h:
                    add(-z,-h)
for w in V:
    for d in (0,1):
        for v in V:
            if v==w:
                continue
            vs=list(range(v+1,n)) if d==0 else list(range(v-1,-1,-1))
            vs=[h for h in vs if h!=w]
            rows=thresholds([edge(w,h) for h in vs],8)
            for s,h in enumerate(vs,1):
                i,j=sorted((v,h))
                for q,z in rows[s].items():
                    add(-edge(w,v),-z,I[q+1,d,i,j])

# Canonicalize only the choice of witnesses, NOT the host coloring.
# x<y is the lexicographically first blue edge with both ends outside
# N_B(0). Each gets its least common blue neighbor with 0. Because xy
# is blue these two neighbors differ. The resulting order may be ANY
# of the twelve rooted orders.
xs=list(range(1,n-1))
ys=list(range(2,n))
X={i:p.id() for i in xs}
Y={i:p.id() for i in ys}
U={i:p.id() for i in range(1,n)}
D={i:p.id() for i in range(1,n)}
for row in (X,Y,U,D):
    add(*row.values())
    atmost(list(row.values()),1)
for x,z in X.items():
    add(-z,-E[0,x])
for y,z in Y.items():
    add(-z,-E[0,y])
for x,a in X.items():
    for y,b in Y.items():
        if x>=y:
            add(-a,-b)
        else:
            add(-a,-b,E[x,y])
for i,j in combinations(range(1,n),2):
    # If ij is eligible, canonical x<=i, and x=i implies y<=j.
    add(-E[i,j],E[0,i],E[0,j],*[z for v,z in X.items() if v<=i])
    add(-X[i],-E[i,j],E[0,j],*[z for v,z in Y.items() if v<=j])
for row,tips in ((X,U),(Y,D)):
    for h,b in tips.items():
        add(-b,E[0,h])
    for v,a in row.items():
        for h,b in tips.items():
            if h==v:
                add(-a,-b)
            else:
                add(-a,-b,edge(v,h))
                add(-a,-E[0,h],-edge(v,h),*[z for u,z in tips.items() if u<=h])

# Encode the twelve relative orders as a disjunction. Along the cycle
# the roles are (0,u,x,y,v); reversing a cycle is the same pattern.
roles=[U,X,Y,D]
sel=[]
patterns=[]
for perm in permutations(range(4)):
    # x<y is already canonical, yielding 12 distinct undirected patterns.
    if perm.index(1)>perm.index(2):
        continue
    z=p.id()
    sel.append(z)
    r=[0]+[1+perm.index(a) for a in range(4)]
    patterns.append(min(tuple(r),tuple([0]+r[:0:-1])))
    for aa,bb in zip(perm,perm[1:]):
        for i,a in roles[aa].items():
            for j,b in roles[bb].items():
                if i>=j:
                    add(-z,-a,-b)
assert len(set(patterns))==12
add(*sel)
print("All rooted orders:",sorted(patterns),flush=True)

def recount(model):
    blue={e for e,z in E.items() if z in model}
    def B(i,j):
        return (min(i,j),max(i,j)) in blue
    for i,j in pairs:
        if not B(i,j) and not any(B(i,h) and B(j,h) for h in V):
            blue.add((i,j))
    print("Saturated BLUE =",sorted(blue),flush=True)
    t=(0,9,1,8,2,7,3,6,4,5)
    orders=[t,tuple(9-i for i in t)]
    hits=[0,0]
    ten=triples=tri=0
    for s in combinations(V,10):
        ten+=1
        for d,o in enumerate(orders):
            hits[d]+=not any(B(s[a],s[b]) for a,b in zip(o,o[1:]))
    for i,j,k in combinations(V,3):
        triples+=1
        tri+=B(i,j) and B(i,k) and B(j,k)
    print("ten-subsets direct reflected triples triangles:",ten,*hits,triples,tri,flush=True)
    assert (ten,*hits,triples,tri)==(646646,0,0,1540,0)

with tempfile.TemporaryDirectory(prefix="rankcut_") as tmp:
    from pathlib import Path
    path=Path(tmp)/"joint.cnf"
    f.to_file(str(path))
    with path.open("rb") as fp:
        print("CNF",f.nv,len(f.clauses),hashlib.file_digest(fp,"sha256").hexdigest(),flush=True)
    # Try a different CDCL engine on this encoding. Keep proof generation
    # enabled; report UNSAT separately from successful proof verification.
    name="cadical195"
    with Solver(name=name,bootstrap_with=f.clauses,with_proof=True) as s:
        if hasattr(s.solver,"configure"):
            s.configure({"lucky":0})
        limit=1600000
        s.conf_budget(limit)
        ans=s.solve_limited()
        print(name,"status",ans,s.accum_stats(),"elapsed",monotonic()-start,flush=True)
        if ans is True:
            recount(set(s.get_model()))
        elif ans is False:
            proof=s.get_proof()
            print("proof lines",len(proof),flush=True)
            with Minisat22(bootstrap_with=f.clauses) as chk:
                bad=not chk.propagate()[0]
                count=0
                for line in proof:
                    if line.startswith("d"):
                        continue
                    c=list(map(int,line.split()))
                    assert c.pop()==0
                    if not bad and chk.propagate(assumptions=[-x for x in c])[0]:
                        print("Non-RUP line; needs full DRAT check",count+1,flush=True)
                        break
                    count+=1
                    if not c:
                        print("Verified through empty clause",count,flush=True)
                        break
                    if not bad:
                        bad=not chk.add_clause(c,no_return=False)
                else:
                    print("Root contradiction independently verified:",bad,flush=True)
```
