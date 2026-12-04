```python
from itertools import combinations, permutations
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
import inspect,zlib,base64

def pair(P,Q,limit):
    k=8
    n=P+Q; A=tuple(range(P));B=tuple(range(P,n))
    succ=A[1:]+A[:1]+B[1:]+B[:1];pred=A[-1:]+A[:-1]+B[-1:]+B[:-1]
    def e(i,j): return 1+i*n+j
    top=n*n
    def new():
        nonlocal top
        top+=1;return top
    s=Solver(name="cadical195");h=Solver(name="cadical195")
    add=s.add_clause
    m=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        a,b,c=e(i,j),e(j,i),new()
        m[i][j]=m[j][i]=c
        add([a,b,c]);add([-a,-b]);add([-a,-c]);add([-b,-c])
    for i,j,l in combinations(range(n),3):
        a,b,c=m[i][j],m[i][l],m[j][l]
        add([-a,-b,c]);add([-a,-c,b]);add([-b,-c,a])
    for i in range(n):
        U=CardEnc.atmost([z for z in m[i] if z],k-1,top_id=top,encoding=EncType.seqcounter)
        top=max(top,U.nv)
        for cl in U: add(cl)
        add([e(i,succ[i])])
    def endpoints(X):
        N=len(X); H={(x,y):new() for x in X for y in X if x!=y}
        for x in X: add([H[succ[x],x]])
        for t in (3,4):
            pats=[p for p in permutations(range(t)) if all(b!=(a+1)%t for a,b in zip(p,p[1:]))]
            for cuts in combinations(X,t):
                ends=cuts[1:]+cuts[:1]
                for p in pats:
                    links=[(ends[a],succ[cuts[b]]) for a,b in zip(p,p[1:])]
                    if any(i==j or succ[j]==i for i,j in links):continue
                    add([-e(i,j) for i,j in links]+[H[succ[cuts[p[0]]],ends[p[-1]]]])
        return H
    def bridge(X,Y,H):
        D={(x,y):new() for x in X for y in Y}
        for (x,y),z in D.items():
            for i in X:
                if i!=x:add([-H[x,i],-e(i,y),z])
        return D
    DA=bridge(A,B,endpoints(A));DB=bridge(B,A,endpoints(B))
    for i in A:
        for j in B:
            add([-DA[i,j],-DB[j,i]])
            add([-e(i,succ[j]),-e(j,succ[i])])
    for X,Y,D in ((A,B,DB),(B,A,DA)):
        for t,x in enumerate(X):
            for d in range(3,P):
                last=X[(t+d-1)%len(X)]
                for j in Y:add([-e(last,x),-e(pred[x],j),-D[j,succ[last]]])
    for i,l in combinations(A,2):
        f,r=new(),new()
        add([-f,-r])
        for j in B:
            add([-e(i,succ[j]),-e(j,succ[l]),f]);add([-e(l,succ[j]),-e(j,succ[i]),r])
    def conj(a,b):
        z=new();add([-z,a]);add([-z,b]);add([-a,-b,z]);return z
    F=[[conj(e(x,y),e(succ[x],pred[y])) for y in B] for x in A]
    R=[[conj(e(y,x),e(succ[y],pred[x])) for y in B] for x in A]
    rotations=[[(i+a)%P if i<P else P+(i-P+b)%Q for i in range(n)] for a in range(P) for b in range(Q)]
    # Favor small-change Hamilton witnesses so each blocker rules out many
    # orientations. Every blocker is checked as an explicit single permutation.
    for i in range(n):
        for row in ([e(i,j) for j in range(n) if i!=j],[e(j,i) for j in range(n) if j!=i]):
            h.add_clause(row)
            for x,y in combinations(row,2):h.add_clause([-x,-y])
    def exchange(M):
        ban=[-e(i,j) for i in range(n) for j in range(n) if i!=j and e(i,j) not in M]
        for bound in (4,6,8,n):
            while h.solve(assumptions=ban+gates[bound]):
                H=set(h.get_model())
                f=tuple(next(j for j in range(n) if i!=j and e(i,j) in H) for i in range(n))
                seen=set();cs=[]
                for x in range(n):
                    if x in seen:continue
                    C=[]
                    while x not in seen:
                        seen.add(x);C.append(x);x=f[x]
                    cs.append(C)
                if len(cs)==1:
                    assert sorted(f)==list(range(n)) and all(e(i,j) in M for i,j in enumerate(f))
                    return tuple((i,j) for i,j in enumerate(f) if j!=succ[i])
                for C in cs:h.add_clause([-e(i,f[i]) for i in C])
        return None
    ht=n*n;gates={n:[]}
    for b in (4,6,8):
        if b>=n:gates[b]=[];continue
        ht+=1;z=ht;gates[b]=[z]
        enc=CardEnc.atmost([-e(i,succ[i]) for i in range(n)],b,top_id=ht,encoding=EncType.seqcounter)
        ht=enc.nv
        for cl in enc:h.add_clause([-z]+cl)
    pending={(i,j) for i in range(P) for j in range(Q)}
    def key(ij):
        i,j=ij;a=min(i,P-i);b=min(j,Q-j)
        return a+b,max(a,b),i,j
    record=sha256();blocks=0
    def install(i,j):
        if (i,j) not in pending:return
        pending.remove((i,j));record.update(bytes([255,i,j]))
        for x in range(P):
            row=R[(x+i)%P]
            for y in range(Q):add([-F[x][y],-row[(y+j)%Q]])
    start=monotonic();stuck=False
    for budget in (100,450,1800,8000,40000,200000,1000000):
        for i,j in sorted(pending,key=key):
            if (i,j) not in pending:continue
            while monotonic()-start<limit:
                s.conf_budget(budget)
                res=s.solve_limited(assumptions=[F[0][0],R[i][j]])
                if res is None:break
                if not res:
                    install(i,j)
                    if P==Q:install((-j)%P,(-i)%P)
                    break
                E=exchange(set(s.get_model()))
                if E is None:stuck=True;break
                record.update(bytes([254,len(E)]+[i for xy in E for i in xy]))
                for r in rotations:add([-e(r[x],r[y]) for x,y in E])
                blocks+=1
            if stuck or monotonic()-start>=limit:break
        if not pending or stuck or monotonic()-start>=limit:break
    s.delete();h.delete()
    return len(pending),blocks,record.digest(),stuck

# Each sandbox run has a fresh filesystem. Print a compact copy of the exact
# kernel for independent replay and for partitioning the remaining lengths.
kernel=inspect.getsource(pair)
print("KERNEL",base64.b85encode(zlib.compress(kernel.encode(),9)).decode(),flush=True)
start=monotonic();total=blocks=positions=0;bad=[];digest=sha256()
for qsum in range(6,29):
    for p in range(3,qsum//2+1):
        q=qsum-p
        left,b,d,stuck=pair(p,q,5 if qsum<22 else 6)
        total+=1;blocks+=b;positions+=p*q-left
        if left:bad.append((p,q,left,b,stuck))
        else:digest.update(bytes((p,q))+d)
    print("through sum",qsum,"types",total,"unresolved",len(bad),"positions",positions,
          "blocker orbits",blocks,"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>236:break
print("unresolved",bad,"certified-type manifest",digest.hexdigest())
```
