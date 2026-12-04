```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Degree 15 first. Both peel schedules attain equality: in each of
# seven passes exactly 28-h edges must be removed in pass h.
# Ending pass h at right endpoints therefore gives, for EVERY j>=h,
# an h-edge red traversal starting at j and going left first. Reverse
# the argument for every left endpoint. In particular 0--h is red
# for h=1,...,7: the path at j=h has to use all h+1 vertices.
N=28
pool=IDPool()
base=[]
def var(*key): return pool.id(key)
def add(*args, dst=None):
    if dst is None: dst=base
    if any(x is True for x in args): return
    dst.append([x for x in args if x is not False])
def neg(x):
    return not x if isinstance(x,bool) else -x
X={(i,j):var("blue",i,j) for i,j in combinations(range(N),2)}
def x(i,j): return X[min(i,j),max(i,j)]

for a,b,c,d in combinations(range(N),4):
    add(-x(a,b),-x(b,c),-x(c,d),-x(d,a))
for i in range(N):
    lits=[x(i,j) for j in range(N) if i!=j]
    base.extend(CardEnc.equals(lits,15,vpool=pool,encoding=EncType.seqcounter).clauses)

# L[i,j,k] means a red k-edge traversal starting at i with first
# step to the right, confined to [i,j]; H starts at j going left.
# Encode equivalences, not just lower bounds, since saturation forces
# positive terminal states. Never impose the linear cut at the anchor
# on the red traversal: here it is legitimate only because v=0.
L,H={},{}
for h in range(1,N):
    for i in range(N-h):
        j=i+h
        for k in range(1,min(8,h)+1):
            for F,oldkey,G,innerkey in (
                (L,(i,j-1,k),H,(i+1,j,k-1)),
                (H,(i+1,j,k),L,(i,j-1,k-1))):
                old=F.get(oldkey,False)
                inner=True if k==1 else G.get(innerkey,False)
                z=False if k==8 else var("L" if F is L else "H",i,j,k)
                F[i,j,k]=z
                red=-x(i,j)
                add(neg(old),z)
                add(neg(red),neg(inner),z)
                add(neg(z),old,red)
                add(neg(z),old,inner)
for k in range(1,8):
    for i in range(N-k): add(L[i,N-1,k])
    for j in range(k,N): add(H[0,j,k])
    add(-x(0,k))
    add(-x(N-1,N-1-k))

def forced_alt(w, gap=None, side=None):
    seq=list(range(len(w)))
    if gap is not None: seq.insert(gap,-1)
    row=[0]*len(seq); col=row.copy()
    for span in range(1,len(seq)):
        for i in range(len(seq)-span):
            j=i+span
            a,b=sorted((seq[i],seq[j]))
            possible=(w[a]=="A" and w[b]=="B") if a>=0 else (
                (b<gap) if side==0 else (b>=gap))
            if possible: continue
            l,r=1+col[j],1+row[i]
            if max(l,r)>=8:return True
            row[i]=max(row[i],l);col[j]=max(col[j],r)
    return False

words=[]
for na in [8,7]:
    for aa in combinations(range(15),na):
        w=["B"]*15
        for i in aa:w[i]="A"
        w="".join(w)
        free=matched=0
        for ch in w:
            if ch=="A":free+=1
            elif free:free-=1;matched+=1
        if matched!=7 or forced_alt(w):continue
        words.append(w)
assert Counter(w.count("A") for w in words)=={8:46,7:46}

# Symbolic outsiders. q[p,k] is the number of anchor-neighbors seen
# before absolute position p. Seven initial outsiders are mandatory,
# so the remaining 20 positions contain 15 neighbors and five outsiders.
q={(p,k):var("count",p,k) for p in range(8,29)
   for k in range(max(0,p-13),min(15,p-8)+1)}
A={p:var("isA",p) for p in range(8,28)}
side={p:var("suffix",p) for p in range(1,28)}
add(q[8,0]);add(q[28,15])
for (p,k),s in q.items():
    if p==28:continue
    add(-s,-x(0,p),q.get((p+1,k+1),False))
    add(-s,x(0,p),q.get((p+1,k),False))
for p in range(1,28):
    for j in range(8,28):
        if j==p:continue
        # If p is outside S, a blue edge to j in S requires the chosen side.
        add(x(0,p),-x(0,j),-x(p,j), side[p] if j>p else -side[p])
for j in range(8,28):
    preds=[]
    for i in range(8,j):
        add(-x(0,i),-x(0,j),-x(i,j),A[i])
        add(-x(0,i),-x(0,j),-x(i,j),-A[j])
        y=var("pred",i,j)
        add(-y,x(0,i));add(-y,A[i]);add(-y,x(i,j))
        preds.append(y)
    add(-x(0,j),A[j],*preds)

def formula(w):
    f=list(base)
    viable={(k,s):not forced_alt(w,k,s) for k in range(16) for s in (0,1)}
    for (p,k),u in q.items():
        if p==28:continue
        if k<15:add(-u,-x(0,p),A[p] if w[k]=="A" else -A[p],dst=f)
        for s in (0,1):
            if not viable[k,s]:
                add(-u,x(0,p),-side[p] if s else side[p],dst=f)
    # All seven initial outsiders have at least four neighbors in S.
    if not viable[0,1]:add(dst=f)
    return f

def check_rup(cnf,proof):
    # Deletions can be ignored for RUP. No CDCL solve is used by the checker.
    digest=sha256(); count=0
    with Minisat22(bootstrap_with=cnf) as chk:
        for line in list(proof or [])+["0"]:
            if line.startswith("d"):continue
            ints=list(map(int,line.split()))
            assert ints[-1]==0
            c=ints[:-1]
            ok,_=chk.propagate(assumptions=[-z for z in c])
            assert not ok, ("not RUP",count,line)
            digest.update((" ".join(map(str,ints))+"\n").encode())
            count+=1
            if not c:return count,digest.digest()
            chk.add_clause(c)
    raise AssertionError("no refutation")

def certificate(model):
    positive={u for u in model if u>0}
    blue={e for e,u in X.items() if u in positive}
    M=[[False]*28 for _ in range(28)]
    for i,j in blue:M[i][j]=M[j][i]=True
    c4=sum(M[i][j] and M[j][k] and M[k][l] and M[l][i]
           for i,j,k,l in combinations(range(28),4))
    a=b=nines=0
    for z in combinations(range(28),9):
        nines+=1
        i,j,k,l,m,n,o,p,r=z
        a+=not(M[i][r] or M[r][j] or M[j][p] or M[p][k] or M[k][o] or M[o][l] or M[l][n] or M[n][m])
        b+=not(M[r][i] or M[i][p] or M[p][j] or M[j][o] or M[o][k] or M[k][n] or M[n][l] or M[l][m])
    print("MODEL",sorted(blue),"sets",nines,20475,"counts",a,b,c4,flush=True)
    assert a==b==c4==0

print("degree-15 branches",len(words),"base clauses",len(base),"variables",pool.top,flush=True)
start=monotonic()
checked=set();total=0;aggregate=sha256()
for budget in (1200,12000,80000):
    pending=[w for w in words if w not in checked]
    for w in pending:
        if monotonic()-start>225:break
        cnf=formula(w)
        with Glucose4(bootstrap_with=cnf,with_proof=True) as sol:
            sol.conf_budget(budget)
            result=sol.solve_limited()
            if result is None:continue
            if result:
                certificate(sol.get_model())
                raise SystemExit
            count,digest=check_rup(cnf,sol.get_proof())
            total+=count;checked.add(w)
            aggregate.update(w.encode()+digest)
    print("budget",budget,"checked",len(checked),"additions",total,
          "seconds",round(monotonic()-start,1),flush=True)
    if len(checked)==len(words) or monotonic()-start>225:break
print("checked by A size",dict(Counter(w.count("A") for w in checked)),
      "aggregate SHA-256",aggregate.hexdigest())
print("unresolved words",[w for w in words if w not in checked])
```
