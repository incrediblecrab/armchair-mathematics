```python
from itertools import combinations, permutations
from hashlib import sha256
from time import monotonic
from fractions import Fraction
from math import comb
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Check sharpness with an explicit orientation, separately from the lower
# bounds. The modified orientation is a local example, not a regular ambient one.
for k,a,b,T in ((6,5,13,56),(7,1,3,12),(8,2,7,27)):
    n=5*k
    edges=[(i,j) for i in range(n) for j in range(n)
           if (j//k-i//k)%5 in (1,2)]
    assert len(edges)==10*k*k
    assert all(sum(x==i for x,y in edges)==2*k for i in range(n))
    edges=[(y,x) if x==0 else (x,y) for x,y in edges]
    ds=[sum(x==i for x,y in edges) for i in range(n)]
    def w(x): return T if x==2*k else max(0,a*x-b)
    assert ds[0]==0 and sum(w(abs(d-2*k)) for d in ds)==T
    mean=Fraction(n*sum(comb(4*k,j)*w(abs(j-2*k)) for j in range(4*k+1)),2**(4*k))
    print("sharp local sink",k,"degree histogram",sorted((d,ds.count(d)) for d in set(ds)),
          "charge",T,"ambient success bound",1-mean/T,flush=True)

# The 290 required pair types have all had complete displacement searches.
# Independently check as many as possible of the remaining 146 by RUP.
# Use a single static CNF per type. Assumptions only steer proof discovery;
# replay gets neither the assumptions nor any external displacement lemmas.
def certify(P,Q,stop):
    n=P+Q
    A=tuple(range(P));B=tuple(range(P,n))
    suc=A[1:]+A[:1]+B[1:]+B[:1];pre=A[-1:]+A[:-1]+B[-1:]+B[:-1]
    def e(i,j):return 1+i*n+j
    top=n*n;cn=[];add=cn.append
    def new():
        nonlocal top
        top+=1
        return top
    m=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        a,b,z=e(i,j),e(j,i),new()
        m[i][j]=m[j][i]=z
        cn.extend(([a,b,z],[-a,-b],[-a,-z],[-b,-z]))
    for i,j,h in combinations(range(n),3):
        a,b,c=m[i][j],m[i][h],m[j][h]
        cn.extend(([-a,-b,c],[-a,-c,b],[-b,-c,a]))
    for i in range(n):
        en=CardEnc.atmost([x for x in m[i] if x],7,top_id=top,encoding=EncType.seqcounter)
        top=max(top,en.nv);cn.extend(en.clauses)
        add([e(i,suc[i])])
    for i in A:
        for j in B:add([-e(i,suc[j]),-e(j,suc[i])])
    for X,Y in ((A,B),(B,A)):
        N=len(X)
        t={(a,b):new() for a in X for b in X if a!=b}
        r={ab:new() for ab in t}
        for (a,b),z in t.items():
            for j in Y:add([-e(a,suc[j]),-e(j,suc[b]),z])
            add([-z,r[a,b]]);add([-z,-r[b,a]])
        for i,a in enumerate(X):
            for d in range(2,N):
                b=X[(i-d)%N]
                for h in range(1,d):
                    g=X[(i-h)%N];add([-r[a,g],-t[g,b],r[a,b]])
    H={(x,y):new() for X in (A,B) for x in X for y in X if x!=y}
    for x in range(n):add([H[suc[x],x]])
    pats=[p for p in permutations(range(3))
          if all(b!=(a+1)%3 for a,b in zip(p,p[1:]))]
    for X in (A,B):
        for c in combinations(X,3):
            ends=c[1:]+c[:1]
            for p in pats:
                links=[(ends[a],suc[c[b]]) for a,b in zip(p,p[1:])]
                if any(i==j or suc[j]==i for i,j in links):continue
                add([-e(i,j) for i,j in links]+[H[suc[c[p[0]]],ends[p[-1]]]])
    D={(i,j):new() for X,Y in ((A,B),(B,A)) for i in X for j in Y}
    for X,Y in ((A,B),(B,A)):
        for i in X:
            for j in Y:
                for h in X:
                    if i!=h:add([-H[i,h],-e(h,j),D[i,j]])
        for t,x in enumerate(X):
            for d in range(3,P):
                last=X[(t+d-1)%len(X)]
                for j in Y:add([-e(last,x),-e(pre[x],j),-D[j,suc[last]]])
    for i in A:
        for j in B:add([-D[i,j],-D[j,i]])
    def both(a,b):
        z=new();cn.extend(([-z,a],[-z,b],[-a,-b,z]));return z
    F=[[both(e(i,j),e(suc[i],pre[j])) for j in B] for i in A]
    R=[[both(e(j,i),e(suc[j],pre[i])) for j in B] for i in A]
    add([F[0][0]])
    def rank(ij):
        i,j=ij;a=min(i,P-i);b=min(j,Q-j)
        return a+b,max(a,b),i,j
    shifts=sorted(((i,j) for i in range(P) for j in range(Q)),key=rank)
    gates=[]
    for i,j in shifts:
        z=new()
        add([-z,R[i][j]]+gates[-1:])
        for x in range(P):
            rr=R[(x+i)%P]
            for y in range(Q):add([-F[x][y],-rr[(y+j)%Q],z])
        gates.append(z)
    # Choose the root at a pair attaining the globally least displacement.
    # A shift seen anywhere then has some root shift of no greater rank.
    add([gates[-1]])
    with Solver(name='g4',bootstrap_with=cn,with_proof=True) as S:
        for g in gates[:-1]:
            if monotonic()>stop:return "budget",0,None
            S.conf_budget(1600)
            res=S.solve_limited(assumptions=[g])
            if res is True:return "SAT residual",0,None
        while monotonic()<stop:
            S.conf_budget(8000)
            res=S.solve_limited()
            if res is False:break
            if res is True:return "SAT residual",0,None
        else:return "budget",0,None
        proof=S.get_proof() or []
    num=0;log=sha256()
    with Solver(name='m22',bootstrap_with=cn) as U:
        for line in proof+["0"]:
            if line.startswith("d"):continue
            xs=list(map(int,line.split()))
            assert xs and xs[-1]==0
            cl=xs[:-1]
            if U.propagate(assumptions=[-x for x in cl])[0]:
                return "not independently RUP",num,None
            num+=1;log.update((line+'\n').encode())
            if not cl:break
            U.add_clause(cl)
    return "RUP",num,log.digest()

required={5*k for k in (6,7,8)}
types={(p,q) for p in range(3,21) for q in range(p,38)
       if any(p+q==n or p+q<=n-3 for n in required)}
assert len(types)==290
old={t for t in types if sum(t)<=28}
assert len(old)==144
begin=monotonic();done=set(old);digest=sha256();bad=[];rup=0
for total in (30,35,29,31,32,40,33,34,36,37):
    group=[]
    for p,q in sorted(t for t in types if sum(t)==total):
        if monotonic()-begin>272:break
        state,num,h=certify(p,q,min(begin+273,monotonic()+14))
        if h is not None:
            done.add((p,q));rup+=num;digest.update(bytes((p,q))+h)
        else:bad.append((p,q,state))
        group.append((p,state,num))
    print("sum",total,"(shorter length,status,RUP additions)",group,
          "seconds",round(monotonic()-begin,1),flush=True)
    if monotonic()-begin>272:break
for n in sorted(required):
    need={t for t in types if sum(t)==n or sum(t)<=n-3}
    print("order",n,"independent pair RUP coverage",len(need&done),"of",len(need))
print("new independent pairs",len(done-old),"new RUP additions",rup,
      "new pair manifest",digest.hexdigest(),"incomplete tried types",bad)
```
