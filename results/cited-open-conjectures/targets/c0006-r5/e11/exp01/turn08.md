```python
from itertools import combinations
from math import comb
from time import monotonic
from pathlib import Path
import tempfile, gzip, hashlib, random
from pysat.card import ITotalizer
from pysat.solvers import Glucose4, Minisat22

# Search around the seven-cycle near-witness without freezing any vertex,
# edge location, or clique. All 34 q4 splits are represented simultaneously.
n=39
V=range(n)
edges=list(combinations(V,2))
idx={ij:k+1 for k,ij in enumerate(edges)}
seed={ij for ij in edges if ij[1]-ij[0]>=6}
for i,js in [(1,[37,38]),(2,[8,9]),(3,[9]),(4,[7,8,9,37,38]),
             (5,[7,8,9,10,37,38]),(32,[37,39]),(33,[37,38,39]),(34,[37,38])]:
    for j in js: seed.symmetric_difference_update([(i-1,j-1)])
assert len(seed)==562
lit={ij:-v if ij in seed else v for ij,v in idx.items()}  # literal for red
F=[]; top=len(edges)
def new():
    global top
    top+=1
    return top

Q=[new() for i in V]
# T[i,h] iff at least h of vertices 0..i-1 are in Q.
T={}
for i in range(1,n+1):
    for h in range(1,min(7,i)+1):
        u=T[i,h]=new()
        v=T.get((i-1,h))
        w=T.get((i-1,h-1))
        x=Q[i-1]
        if v: F.append([-v,u])
        if h==1: F.append([-x,u])
        else: F.append([-w,-x,u])
        vv=[v] if v else []
        F.append([-u,x]+vv)
        if h>1: F.append([-u,w]+vv)
F.extend([[T[n,6]],[-T[n,7]]])
L=[new() for _ in V]; R=[new() for _ in V]
for i in V:
    F.extend([[-L[i],-Q[i]],[-R[i],-Q[i]]])
    if (i,4) in T:
        F.extend([[-L[i],-T[i,4]],[-R[i],T[i,4]]])
    else: F.append([-R[i]])
for (i,j),v in lit.items(): F.append([-v,L[i],R[j]])

maxd=32
tot=ITotalizer(lits=list(idx.values()),ubound=maxd,top_id=top)
F.extend(tot.cnf.clauses)
base=len(F)
root=Path(tempfile.mkdtemp(prefix="mc7-flips-",dir="."))
start=monotonic()
rng=random.Random(7413)
def violations(red,limit=96):
    # Enumerate only through viable DP states; every returned clause is
    # a literal transcription of one of the two paper-defined subgraphs.
    adj=[0]*n
    for i,j in red: adj[i]|=1<<j
    def bits(m):
        while m:
            x=m&-m; yield x.bit_length()-1; m-=x
    def edge(i,j):
        return lit[i,j] if i<j else lit[j,i]
    reach=[None,adj]
    for k in range(2,7):
        prev=reach[-1]
        row=[]
        for i in V:
            u=0
            for j in bits(adj[i]): u|=prev[j]
            row.append(u)
        reach.append(row)
    mc=[]
    def walk(i,j,t,path):
        if len(mc)>=limit: return
        if t==1:
            v=path+[j]
            mc.append(tuple(sorted([-edge(a,b) for a,b in zip(v,v[1:])]+[-edge(v[0],j)])))
            return
        for h in bits(adj[i]&((1<<j)-1)):
            if reach[t-1][h] & (1<<j): walk(h,j,t-1,path+[h])
    for i in V:
        for j in bits(adj[i]&reach[6][i]): walk(i,j,6,[i])
    # Good[s][i,j] means an exact blue zigzag on s vertices with fixed
    # outer edge ij, starting at i for odd s, j for even s.
    good=[None,None,{(i,j):1 for i,j in edges if (i,j) not in red}]
    for s in range(3,8):
        old=good[-1]; g={}
        for i,j in edges:
            if j-i<s-1 or (i,j) in red: continue
            if s%2: mask=sum(1<<h for h in range(i+1,j) if (h,j) in old)
            else: mask=sum(1<<h for h in range(i+1,j) if (i,h) in old)
            if mask: g[i,j]=mask
        good.append(g)
    ap=[]
    def zig(i,j,s,path):
        if len(ap)>=limit: return
        p=path+[edge(i,j)]
        if s==2: ap.append(tuple(sorted(p))); return
        for h in bits(good[s][i,j]):
            if s%2: zig(h,j,s-1,p)
            else: zig(i,h,s-1,p)
    for i,j in good[7]: zig(i,j,7,[])
    return mc,ap

def direct(red):
    E=[bytearray(n) for _ in V]
    for i,j in red: E[i][j]=1
    mc=ap=0
    for a,b,c,d,e,f,g in combinations(V,7):
        mc+=bool(E[a][b] and E[b][c] and E[c][d] and E[d][e] and E[e][f] and E[f][g] and E[a][g])
        ap+=not(E[a][g] or E[b][g] or E[b][f] or E[c][f] or E[c][e] or E[d][e])
    return mc,ap

seen=set()
def learn(sol,clauses):
    for cl in clauses:
        if cl not in seen:
            seen.add(cl); F.append(list(cl)); sol.add_clause(list(cl))

def certify(bound):
    H=F+[[-tot.rhs[bound]]]
    with Glucose4(bootstrap_with=H,with_proof=True) as rep:
        rep.conf_budget(180000)
        if rep.solve_limited() is not False: return "replay UNKNOWN"
        proof=rep.get_proof()
    rows=[]
    with Minisat22(bootstrap_with=H) as ck:
        for line in list(proof)+["0"]:
            if not line or line.startswith("d"): continue
            cl=list(map(int,line.split())); assert cl.pop()==0
            assert not ck.propagate(assumptions=[-x for x in cl])[0],(bound,len(rows))
            rows.append(cl)
            if not cl: break
            ck.add_clause(cl)
    assert rows[-1]==[]
    h=hashlib.sha256()
    for ext,ls,head in [("cnf",H,f"p cnf {tot.top_id} {len(H)}\n"),("rup",rows,"")]:
        with gzip.open(root/f"d{bound}.{ext}.gz","wb",compresslevel=1) as f:
            data=(head+"".join(" ".join(map(str,cl+[0]))+"\n" for cl in ls)).encode()
            f.write(data); h.update(data)
    return (len(rows),h.hexdigest()[:20])

initial=violations(seed)
assert (len(initial[0]),len(initial[1]))==(7,0)
print("seed exact cycles",[[tuple(x+1 for x in edges[abs(v)-1]) for v in cl] for cl in initial[0]],flush=True)
last=-1; models=0; best=(7,0)
with Glucose4(bootstrap_with=F) as sol:
    sol.set_phases([-v for v in idx.values()]+[Q[i] if 16<=i<22 else -Q[i] for i in V])
    learn(sol,initial[0])
    for bound in [2,4,6,8,10,12,16,20,24,32,None]:
        if monotonic()-start>235: break
        t=monotonic()
        while monotonic()-start<245 and monotonic()-t<65:
            ass=[] if bound is None else [-tot.rhs[bound]]
            sol.conf_budget(20000)
            res=sol.solve_limited(assumptions=ass)
            if res is None: continue
            if not res:
                print("bound",bound,"UNSAT","models",models,"pattern clauses",len(seen),
                      "elapsed",round(monotonic()-start,1),flush=True)
                if bound is not None: last=bound
                break
            pos={x for x in sol.get_model() if x>0}
            flip={ij for ij,v in idx.items() if v in pos}
            red=seed^flip
            q=[i for i in V if Q[i] in pos]
            assert len(q)==6 and (bound is None or len(flip)<=bound)
            assert all((i<q[3] and i not in q) or (j>q[3] and j not in q) for i,j in red)
            mc,ap=violations(red)
            models+=1
            if len(mc)+len(ap)<sum(best):
                best=(len(mc),len(ap))
                print("improved counts",best,"Q",[i+1 for i in q],"flips",
                      sorted((i+1,j+1) for i,j in flip),flush=True)
            if not mc and not ap:
                counts=direct(red); assert counts==(0,0)
                print("COUNTEREXAMPLE Q",[i+1 for i in q],"RED",sorted((i+1,j+1) for i,j in red),
                      "subsets",comb(n,7),"counts",counts,flush=True)
                raise SystemExit
            before=len(seen)
            learn(sol,mc+ap)
            assert len(seen)>before
        else:
            print("bound",bound,"UNKNOWN","models",models,"pattern clauses",len(seen),flush=True)
if last>=0:
    print("largest refuted Hamming ball",last,"RUP",certify(last),flush=True)
print("best",best,"elapsed",round(monotonic()-start,1),flush=True)
```
