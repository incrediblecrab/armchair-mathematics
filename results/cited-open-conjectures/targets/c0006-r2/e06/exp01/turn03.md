```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import hashlib, gzip, pysat
from pysat.solvers import Solver

work = Path(mkdtemp(prefix="mc4-ap8-branches-"))
print("Artifacts:", work, "PySAT:", pysat.__version__, flush=True)
V = range(1, 25)
W = range(1, 26)
parent = list(map(lambda x: int(x, 16),
    "2dffc0 3ffe00 1fff00 5bff8 3ffc0 16ffe b7ff ff80 7fd0 3fe0 ff0 fc0 7e0 290 1c8 a4 52 29 0 0 0 0 0 0".split()))

def formula(p=None):
    clauses = []
    nv = 0
    def var():
        nonlocal nv
        nv += 1
        return nv
    def add(*c):
        clauses.append(list(c))
    vertices = V if p is None else W
    E = {(a,b):var() for a,b in combinations(vertices,2)}
    D = {}
    for m in range(2,8):
        # Both possible skip dependencies have strictly shorter span.
        for span in range(m-1,24):
            for i in range(1,25-span):
                j = i+span
                z = D[m,i,j] = var()
                oldkey = (m,i,j-1) if m%2==0 else (m,i+1,j)
                skip = [D[oldkey]] if span > m-1 else []
                child = ([] if m==2 else
                         [D[m-1,i+1,j] if m%2==0 else D[m-1,i,j-1]])
                # z = skip OR (blue(i,j) AND child), empty child = true.
                if skip:
                    add(-skip[0],z)
                add(E[i,j],z,*[-h for h in child])
                add(-z,-E[i,j],*skip)
                if child:
                    add(-z,child[0],*skip)
                if m >= 4:
                    add(-z,D[m-2,i,j])
    for i,j in combinations(V,2):
        if j-i>=7:
            add(E[i,j],-D[7,i+1,j])
    if p is not None:
        for i in V:
            x = E[i,25]
            if i<p:
                add(x)
            elif i==p or i>19:
                add(-x)
            else:
                h = D[6,i,24]
                add(-x,h)
                add(x,-h)
    # A red quadrilateral exists iff a pair has a common red neighbour
    # inside its open interval and another outside. Includes the F test.
    for i,j in combinations(vertices,2):
        if j-i<2 or j-i==len(vertices)-1:
            continue
        z = var()
        for b in range(i+1,j):
            add(-E[i,b],-E[b,j],z)
        for t in range(1,i):
            add(-E[t,i],-E[t,j],-z)
        for t in range(j+1,len(vertices)+1):
            add(-E[i,t],-E[j,t],-z)
    if p is None:
        return nv,clauses,E,D

    # Valid cuts for ANY avoiding 25-colouring, including a canonical one:
    # in the cyclic order starting after v, red neighbours have no red MP3
    # (it closes through v). Their longest-red-path ranks split them into
    # two blue cliques of size <=7. Thus blue degree >=10 at every vertex.
    # Peel leftmost blue into each right endpoint, then rightmost blue from
    # each left endpoint, alternating. Each pass isolates the corresponding
    # extreme; an edge surviving six passes extends backwards to a blue
    # AP8. Thus blue edge count <=24+23+22+21+20+19=129, and the sum of
    # blue degree excesses over 10 is <=8.
    def unary(xs,cap,exact):
        if len(xs)==1:
            return xs
        n=len(xs)//2
        a,b=unary(xs[:n],cap,exact),unary(xs[n:],cap,exact)
        out=[var() for _ in range(min(cap,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                k=i+j
                if 0<k<=len(out):
                    add(*([-a[i-1]] if i else []),
                        *([-b[j-1]] if j else []),out[k-1])
                if exact and k<len(out):
                    add(-out[k],*([a[i]] if i<len(a) else []),
                        *([b[j]] if j<len(b) else []))
        for lo,hi in zip(out,out[1:]):
            add(-hi,lo)
        return out
    excess=[]
    for i in W:
        xs=[-E[min(i,j),max(i,j)] for j in W if i!=j]
        deg=unary(xs,19,True)
        add(deg[9])
        add(-deg[18])
        excess.extend(deg[10:18])
    add(-unary(excess,9,False)[8])
    return nv,clauses,E,D

def matrix(rows):
    n=len(rows)
    R=[[0]*(n+1) for _ in range(n+1)]
    for i,mask in enumerate(rows,1):
        assert 0<=mask<1<<(n-i)
        for j in range(i+1,n+1):
            R[i][j]=R[j][i]=(mask>>(j-i-1))&1
    return R

def independent(rows):
    R=matrix(rows)
    vs=range(1,len(rows)+1)
    n4=nr=n8=nb=0
    for a,b,c,d in combinations(vs,4):
        n4+=1
        nr+=R[a][b]&R[b][c]&R[c][d]&R[d][a]
    for a,b,c,d,e,f,g,h in combinations(vs,8):
        n8+=1
        nb+=not (R[a][h]|R[h][b]|R[b][g]|R[g][c]|R[c][f]|R[f][d]|R[d][e])
    return n4,nr,n8,nb

r=matrix(parent)
assert independent(parent)==(10626,0,735471,0)
nv,cs,E,D=formula()
with Solver(name="m22",bootstrap_with=cs) as s:
    assert s.solve(assumptions=[x if r[i][j] else -x for (i,j),x in E.items()])
    model=set(s.get_model())
for m in range(2,8):
    order=[(t//2 if t%2==0 else -1-t//2) if m%2==0 else
           (-1-t//2 if t%2==0 else t//2) for t in range(m)]
    hits={(u[0],u[-1]) for u in combinations(V,m)
          if not any(r[u[a]][u[b]] for a,b in zip(order,order[1:]))}
    for (layer,i,j),z in D.items():
        if layer==m:
            truth=(any((i,t) in hits for t in range(i+1,j+1)) if m%2==0
                   else any((t,j) in hits for t in range(i,j)))
            assert truth==(z in model),(m,i,j,truth)
print("Independent parent audit passed:",len(D),"gates and both copy counts.",flush=True)

def retain_and_check(p,nv,cs,lines):
    cnf=("p cnf %d %d\n"%(nv,len(cs))+
         "".join(" ".join(map(str,c))+" 0\n" for c in cs)).encode()
    proof="".join(line+"\n" for line in lines).encode()
    for ext,data in [("cnf",cnf),("drup",proof)]:
        (work/f"p{p}.{ext}.gz").write_bytes(gzip.compress(data,mtime=0))
    with Solver(name="m22") as checker:
        root=any(not checker.add_clause(c,no_return=False) for c in cs)
        checked=0
        if not root:
            for line in lines:
                if not line or line.startswith("d"):
                    continue
                nums=list(map(int,line.split()))
                assert nums[-1]==0
                c=nums[:-1]
                ok,_=checker.propagate(assumptions=[-x for x in c])
                assert not ok,("not RUP",p,checked,c)
                checked+=1
                if not c or not checker.add_clause(c,no_return=False):
                    break
            else:
                raise RuntimeError(("no checked contradiction",p))
    print("CHECKED",p,"RUP additions",checked,"SHA256 CNF/DRUP",
          hashlib.sha256(cnf).hexdigest(),hashlib.sha256(proof).hexdigest(),flush=True)

start=monotonic()
statuses={}
for p in [25,*range(24,14,-1),1,15,2,14,3,13,4,12,5,11,6,10,7,9,8]:
    if monotonic()-start>235:
        break
    nv,cs,E,D=formula(p)
    t=monotonic()
    with Solver(name="g4",bootstrap_with=cs,with_proof=True) as s:
        s.set_phases([x if r[i][j] else -x for (i,j),x in E.items() if j<25])
        s.conf_budget(9000)
        result=s.solve_limited()
        statuses[p]=result
        print("branch",p,"result",result,"conflicts",s.accum_stats()["conflicts"],
              "solver seconds",round(monotonic()-t,2),flush=True)
        if result is False:
            retain_and_check(p,nv,cs,s.get_proof())
        if result is True:
            M=set(s.get_model())
            rows=[sum(1<<(j-i-1) for j in range(i+1,26) if E[i,j] in M) for i in W]
            cert=independent(rows)
            print("p",p,"row masks:",*(f"{x:x}" for x in rows),flush=True)
            print("four-sets, red MC4, eight-sets, blue AP8:",cert,flush=True)
            assert cert==(12650,0,1081575,0)
            break
print("SAT:",[p for p,v in statuses.items() if v is True],
      "checked UNSAT:",sorted(p for p,v in statuses.items() if v is False),
      "unresolved:",sorted(set(W)-{p for p,v in statuses.items() if v is not None}),
      flush=True)
```
