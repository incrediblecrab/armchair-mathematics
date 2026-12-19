```python
from itertools import combinations, permutations
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Independent single-root proof: rotate to a forward witness participating
# in the globally least ranked forward/reverse displacement. This replaces
# all previously installed displacement lemmas by one explicit symmetry rule.
def certify(P,Q,seconds=12):
    n=P+Q
    A=tuple(range(P)); B=tuple(range(P,n))
    suc=A[1:]+A[:1]+B[1:]+B[:1]; pre=A[-1:]+A[:-1]+B[-1:]+B[:-1]
    def e(i,j): return i*n+j+1
    v=n*n; cn=[]
    def new():
        nonlocal v
        v+=1
        return v
    def add(*xs): cn.append(list(xs))
    m=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        a,b,z=e(i,j),e(j,i),new()
        m[i][j]=m[j][i]=z
        add(a,b,z); add(-a,-b); add(-a,-z); add(-b,-z)
    for i,j,h in combinations(range(n),3):
        a,b,c=m[i][j],m[i][h],m[j][h]
        add(-a,-b,c); add(-a,-c,b); add(-b,-c,a)
    for i in range(n):
        en=CardEnc.atmost([x for x in m[i] if x],7,top_id=v,encoding=EncType.seqcounter)
        v=max(v,en.nv); cn.extend(en.clauses)
        add(e(i,suc[i]))
    for i in A:
        for j in B: add(-e(i,suc[j]),-e(j,suc[i]))
    for X,Y in ((A,B),(B,A)):
        N=len(X)
        t={(a,b):new() for a in X for b in X if a!=b}
        r={ab:new() for ab in t}
        for (a,b),z in t.items():
            for j in Y: add(-e(a,suc[j]),-e(j,suc[b]),z)
            add(-z,r[a,b]); add(-z,-r[b,a])
        for i,a in enumerate(X):
            for d in range(2,N):
                b=X[(i-d)%N]
                for h in range(1,d):
                    g=X[(i-h)%N]; add(-r[a,g],-t[g,b],r[a,b])
        for i,first in enumerate(X):
            for d in range(3,P):
                last=X[(i+d-1)%N]
                for j in Y: add(-e(last,first),-e(pre[first],suc[j]),-e(j,suc[last]))
    def conj(a,b):
        z=new(); add(-z,a); add(-z,b); add(-a,-b,z); return z
    F=[[conj(e(x,y),e(suc[x],pre[y])) for y in B] for x in A]
    R=[[conj(e(y,x),e(suc[y],pre[x])) for y in B] for x in A]
    add(F[0][0])
    shifts=sorted(((i,j) for i in range(P) for j in range(Q)),
                  key=lambda p:(min(p[0],P-p[0])+min(p[1],Q-p[1]),p))
    g=None
    for i,j in shifts:
        z=new()
        if g is None: add(-z,R[i][j])
        else: add(-z,g,R[i][j])
        for x in range(P):
            for y in range(Q): add(-F[x][y],-R[(x+i)%P][(y+j)%Q],z)
        g=z
    add(g)
    H=Solver(name="cadical195")
    for x in range(n):
        for row in ([e(x,y) for y in range(n) if y!=x],[e(y,x) for y in range(n) if y!=x]):
            H.add_clause(row)
            for a,b in combinations(row,2): H.add_clause([-a,-b])
    gates={n:[]}; ht=n*n
    for b in (4,6,8):
        if b>=n: continue
        ht+=1; gate=ht;gates[b]=[gate]
        en=CardEnc.atmost([-e(i,suc[i]) for i in range(n)],b,
                          top_id=ht,encoding=EncType.seqcounter); ht=en.nv
        for cl in en: H.add_clause([-gate]+cl)
    def exchange(M):
        bans=[-e(i,j) for i in range(n) for j in range(n) if i!=j and e(i,j) not in M]
        for b in sorted(gates):
            while H.solve(assumptions=bans+gates[b]):
                D=set(H.get_model())
                f=tuple(next(j for j in range(n) if i!=j and e(i,j) in D) for i in range(n))
                assert sorted(f)==list(range(n))
                seen=set(); cs=[]
                for x in range(n):
                    if x in seen: continue
                    L=[]
                    while x not in seen:
                        seen.add(x); L.append(x); x=f[x]
                    cs.append(L)
                if len(cs)==1:
                    assert all(e(i,j) in M for i,j in enumerate(f))
                    return [(i,j) for i,j in enumerate(f) if j!=suc[i]]
                for L in cs: H.add_clause([-e(i,f[i]) for i in L])
        return None
    wall=monotonic(); blocks=0; proof=None; log=sha256()
    with Solver(name='g4',bootstrap_with=cn,with_proof=True) as S:
        while monotonic()-wall<seconds:
            S.conf_budget(18000)
            res=S.solve_limited()
            if res is None: continue
            if res is False:
                proof=S.get_proof() or []
                break
            E=exchange(set(S.get_model()))
            if E is None: break
            blocks+=1
            log.update(bytes([len(E)]+[i for xy in E for i in xy]))
            for a in range(P):
                for b in range(Q):
                    r=A[a:]+A[:a]+B[b:]+B[:b]
                    cl=[-e(r[i],r[j]) for i,j in E]
                    cn.append(cl); S.add_clause(cl)
    H.delete()
    if proof is None: return False,blocks,0,None
    num=0
    with Solver(name="m22",bootstrap_with=cn) as U:
        for line in proof+["0"]:
            if line.startswith("d"): continue
            xs=list(map(int,line.split()))
            assert xs[-1]==0
            cl=xs[:-1]
            assert not U.propagate(assumptions=[-x for x in cl])[0],(P,Q,line)
            num+=1; log.update((' '.join(map(str,xs))+'\n').encode())
            if not cl: break
            U.add_clause(cl)
    return True,blocks,num,log.digest()

begin=monotonic(); manifest=sha256(); bad=[]; good=bl=rup=0
for total in range(6,29):
    this=[]
    for p in range(3,total//2+1):
        if monotonic()-begin>253: break
        q=total-p
        ok,b,r,h=certify(p,q,5 if total<25 else 7)
        if ok:
            good+=1; manifest.update(bytes((p,q))+h)
        else: bad.append((p,q))
        bl+=b; rup+=r; this.append((p,ok,b,r))
    print("sum",total,"(p,certified,blockers,RUP)",this,
          "elapsed",round(monotonic()-begin,1),flush=True)
    if monotonic()-begin>253: break
print("independently replayed pair types",good,"blocker orbits",bl,"RUP",rup,
      "unresolved in this replay",bad,"manifest",manifest.hexdigest())
```
