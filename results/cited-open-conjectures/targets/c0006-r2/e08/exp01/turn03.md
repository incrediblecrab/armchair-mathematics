```python
import hashlib, random, time
from itertools import combinations
import numpy as np
from pysat.card import ITotalizer
from pysat.solvers import Solver

start = time.monotonic()
rows = tuple(int(s, 16) for s in
    "2dffc0 3ffe00 1fff00 5bff8 3ffc0 16ffe b7ff ff80 7fd0 3fe0 ff0 fc0 7e0 290 1c8 a4 52 29 0 0 0 0 0 0".split())
def oldred(i,j):
    return (rows[i] >> (j-i-1)) & 1

pairs = list(combinations(range(28),2))
old = list(combinations(range(24),2))
E = np.zeros((28,28), dtype=np.int32)
for v,(i,j) in enumerate(pairs,1):
    E[i,j] = E[j,i] = v
def p(s,i):
    return 379 + 24*s + i
fixed = (1,8,9,14)
def order(g):
    return sorted(range(28), key=lambda x: (x,4) if x<24 else (g[x-24],x-24))
def assume_gaps(g):
    return [v for s,h in enumerate(g)
            for v in ([p(s,h-1)] if h else []) + ([-p(s,h)] if h<24 else [])]

mis = [int(E[i,j]) * (1-2*oldred(i,j)) for i,j in old]
assert len(mis)==276 and sum(x<0 for x in mis)==158
tot = ITotalizer(lits=mis,ubound=8,top_id=p(3,23))
base = [[-p(s,i+1),p(s,i)] for s in range(4) for i in range(23)]
base += [[-p(s,i),p(s+1,i)] for s in range(3) for i in range(24)]
assert len(base)==164
base += tot.cnf.clauses
a,b,c,d = np.array(list(combinations(range(28),4)),dtype=np.int16).T
rng = random.Random(413)
zig = (0,8,1,7,2,6,3,5,4)

def cut(w):
    n,*z = w
    assert len(set(z))==len(z)==n
    for part in ([x for x in z if x<24],[x for x in z if x>=24]):
        assert part==sorted(part)
    if n==4:
        path,sgn = z+z[:1],-1
    else:
        assert n==9
        path,sgn = [z[i] for i in zig],1
    cl = [sgn*int(E[x,y]) for x,y in zip(path,path[1:])]
    for x,y in zip(z,z[1:]):
        if x<24<=y: cl.append(-p(y-24,x))
        if y<24<=x: cl.append(p(x-24,y))
    return cl

def separate(R,ids):
    reds = np.flatnonzero(R[a,b]&R[b,c]&R[c,d]&R[a,d])
    B = np.triu(~R,1)
    D = {2:B.astype(np.int64)}
    for m in range(3,10):
        H = D[m-1]
        Z = H[::-1].cumsum(axis=0)[::-1] if m%2 else H.cumsum(axis=1)
        D[m] = B*(Z-H)
    ends = D[9].ravel().cumsum()
    nr,nb = len(reds),int(ends[-1])
    out=[]
    for h in (reds if nr<=100 else rng.sample(reds.tolist(),100)):
        out.append((4,ids[a[h]],ids[b[h]],ids[c[h]],ids[d[h]]))
    for k in (range(nb) if nb<=128 else rng.sample(range(nb),128)):
        ij=int(ends.searchsorted(k,side="right"))
        i,j=divmod(ij,28)
        q=k-(int(ends[ij-1]) if ij else 0)
        z=[i,j]
        for m in range(9,2,-1):
            for t in range(i+1,j):
                h=int(D[m-1][t,j] if m%2 else D[m-1][i,t])
                if q<h:
                    z.append(t)
                    if m%2: i=t
                    else: j=t
                    break
                q-=h
            else:
                raise AssertionError("invalid rank")
        out.append((9,*(ids[x] for x in sorted(z))))
    return nr,nb,out

def certify_object(R,ids,g):
    rr=[sum(int(R[i,j])<<(j-i-1) for j in range(i+1,28)) for i in range(28)]
    A=[[False]*28 for _ in range(28)]
    for i,j in pairs:
        A[i][j]=bool((rr[i]>>(j-i-1))&1)
    nr=n4=nb=n9=0
    for i,j,k,l in combinations(range(28),4):
        n4+=1
        nr+=A[i][j] and A[j][k] and A[k][l] and A[i][l]
    for i,j,k,l,m,n,o,s,t in combinations(range(28),9):
        n9+=1
        nb+=not(A[i][t] or A[j][t] or A[j][s] or A[k][s] or
                A[k][o] or A[l][o] or A[l][n] or A[m][n])
    edits=[(i+1,j+1) for i,j in old if A[ids.index(i)][ids.index(j)]!=oldred(i,j)]
    print("HEX"," ".join(format(x,"x") for x in rr),flush=True)
    print("GAPS",g,"EDITS",edits,"COUNTS",nr,n4,nb,n9,flush=True)
    assert (nr,n4,nb,n9)==(0,20475,0,6906900)
    return len(edits)

seed=np.zeros(379,dtype=bool)
cls=list(range(24))+[g-1 for g in fixed]
for i,j in pairs:
    x,y=sorted((cls[i],cls[j]))
    seed[E[i,j]]= x!=y and oldred(x,y)
ids=order(fixed)
nr,nb,seedw=separate(seed[E[np.ix_(ids,ids)]],ids)
print("SEED",nr,nb,flush=True)
assert (nr,nb)==(0,12)

S=Solver(name="g4",bootstrap_with=base)
cuts={}
def add(w,truth=None):
    if w in cuts:
        assert truth is None
        return
    cl=cut(w)
    if truth is not None:
        assert not any(bool(truth[abs(v)])==(v>0) for v in cl)
    cuts[w]=cl
    S.add_clause(cl)
for w in seedw: add(w)
S.set_phases([i if seed[i] else -i for i in range(1,379)]+assume_gaps(fixed))

def test(mode,bound,deadline):
    ass=[-tot.rhs[bound]]+(assume_gaps(fixed) if mode=="fixed" else [])
    models=0
    last=t=time.monotonic()
    while time.monotonic()<deadline:
        S.conf_budget(3000)
        ans=S.solve_limited(assumptions=ass)
        if ans is False:
            print("UNSAT",mode,bound,"models",models,"cuts",len(cuts),
                  "seconds",round(time.monotonic()-t,2),flush=True)
            return ass
        if ans is True:
            m=np.asarray(S.get_model(),dtype=np.int32)
            truth=np.zeros(tot.top_id+1,dtype=bool)
            truth[m[m>0]]=True
            g=tuple(sum(bool(truth[p(s,i)]) for i in range(24)) for s in range(4))
            assert g==tuple(sorted(g)) and (mode!="fixed" or g==fixed)
            assert sum(bool(truth[abs(v)])==(v>0) for v in mis)<=bound
            ids=order(g)
            R=truth[E[np.ix_(ids,ids)]]
            nr,nb,ws=separate(R,ids)
            models+=1
            if not ws:
                assert nr==nb==0 and certify_object(R,ids,g)<=bound
                raise SystemExit
            for w in ws: add(w,truth)
        if time.monotonic()-last>25:
            print("ACTIVE",mode,bound,"models",models,"cuts",len(cuts),flush=True)
            last=time.monotonic()
    print("UNKNOWN",mode,bound,"models",models,"cuts",len(cuts),flush=True)
    return None

def proof(mode,bound,ass,seconds):
    deadline=time.monotonic()+seconds
    cnf=base+list(cuts.values())+[[x] for x in ass]
    fmt=lambda cl: " ".join(map(str,cl))+" 0\n"
    digest=hashlib.sha256()
    digest.update(f"p cnf {tot.top_id} {len(cnf)}\n".encode())
    for cl in cnf: digest.update(fmt(cl).encode())
    with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as prover:
        while time.monotonic()<deadline:
            prover.conf_budget(3000)
            r=prover.solve_limited()
            if r is False: break
            assert r is None
        else:
            print("PROOF TIMEOUT",mode,bound,flush=True)
            return
        lines=prover.get_proof()
    added=0
    empty=False
    pd=hashlib.sha256()
    with Solver(name="m22",bootstrap_with=cnf) as check:
        for line in list(lines)+["0"]:
            if line.startswith("d"): continue
            ints=list(map(int,line.split()))
            assert ints[-1]==0
            cl=ints[:-1]
            ok,_=check.propagate(assumptions=[-v for v in cl])
            if ok:
                print("RUP NOT VERIFIED",mode,bound,"at",added+1,flush=True)
                return
            check.add_clause(cl)
            added+=1
            pd.update((" ".join(map(str,ints))+"\n").encode())
            if not cl:
                empty=True
                break
            if added%256==0 and time.monotonic()>deadline:
                print("CHECK TIMEOUT",mode,bound,added,flush=True)
                return
    assert empty
    print("RUP VERIFIED",mode,bound,"clauses",len(cnf),"additions",added,
          "cnf_sha256",digest.hexdigest(),"rup_sha256",pd.hexdigest(),flush=True)

for mode in ("fixed","variable"):
    for bnd in (1,2,4,8):
        ass=test(mode,bnd,start+225)
        if ass is None: break
        if (mode,bnd) in (("fixed",8),("variable",2),("variable",4)):
            proof(mode,bnd,ass,12)
        if (mode,bnd)==("variable",8):
            proof(mode,bnd,ass,max(5,start+275-time.monotonic()))
S.delete()
tot.delete()
```
