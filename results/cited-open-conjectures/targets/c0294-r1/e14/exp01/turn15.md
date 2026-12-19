```python
from itertools import combinations, combinations_with_replacement, product
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver

# Certify all cyclic triples at once for n<=40. No class-size bound:
# the relaxation uses only equivalence of missing edges and the given cycles.
# Glucose supplies the additions; a separate instance accepts each addition
# only on unit-propagation conflict, never by invoking its search routine.
def certify(ls):
    n=sum(ls)
    C=[]; s=0
    for p in ls:
        C.append(tuple(range(s,s+p))); s+=p
    nxt=sum((X[1:]+X[:1] for X in C),())
    prv=sum((X[-1:]+X[:-1] for X in C),())
    def e(i,j): return i*n+j+1
    v=n*n
    def var():
        nonlocal v
        v+=1
        return v
    cn=[]; add=cn.append
    miss=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        a,b,z=e(i,j),e(j,i),var()
        miss[i][j]=miss[j][i]=z
        add([a,b,z]);add([-a,-b]);add([-a,-z]);add([-b,-z])
    for i,j,l in combinations(range(n),3):
        a,b,c=miss[i][j],miss[j][l],miss[i][l]
        add([-a,-b,c]);add([-a,-c,b]);add([-b,-c,a])
    for i in range(n): add([e(i,nxt[i])])
    for t,X in enumerate(C):
        Y=C[(t+1)%3]; good=[]
        for i,j in product(X,Y):
            add([-e(j,i),miss[prv[i]][nxt[j]]])
            add([-e(i,nxt[j]),-e(j,nxt[i])])
            z=var();good.append(z)
            add([-z,e(i,j)]);add([-z,e(nxt[i],prv[j])])
        add(good)
        if t==0: add([good[0]])
        for i,h in combinations(X,2):
            f,r=var(),var()
            add([-f,-r])
            for j in Y:
                add([-e(i,nxt[j]),-e(j,nxt[h]),f])
                add([-e(h,nxt[j]),-e(j,nxt[i]),r])
    for a,b,c in product(*C):
        for i,j,l in ((a,b,c),(a,c,b)):
            add([-e(i,nxt[j]),-e(j,nxt[l]),-e(l,nxt[i])])
    with Solver(name='g4',bootstrap_with=cn,with_proof=True) as S:
        S.conf_budget(180000)
        res=S.solve_limited()
        if res is not False: return res,0,None
        proof=S.get_proof() or []
    digest=sha256(); count=0
    with Solver(name='m22',bootstrap_with=cn) as U:
        for line in proof+['0']:
            if line.startswith('d'): continue
            nums=list(map(int,line.split()))
            assert nums[-1]==0
            clause=nums[:-1]
            assert not U.propagate(assumptions=[-i for i in clause])[0], (ls,line)
            digest.update((' '.join(map(str,nums))+'\n').encode())
            count+=1
            if not clause: break
            U.add_clause(clause)
    return False,count,digest.digest()

start=monotonic(); total=rup=0; failed=[]; manifest=sha256()
for a in range(3,14):
    group=0
    for b in range(a,(40-a)//2+1):
        for c in range(b,41-a-b):
            ls=(a,b,c)
            res,num,digest=certify(ls)
            if res is not False:
                failed.append((ls,res))
                if len(failed)<=4: print("unresolved",ls,res,flush=True)
            else:
                manifest.update(bytes(ls)+digest);rup+=num
            total+=1;group+=1
    print("shortest",a,"types",group,"cumulative",total,"unresolved",len(failed),
          "RUP additions",rup,"seconds",round(monotonic()-start,1),flush=True)
print("triple manifest",manifest.hexdigest(),"all unresolved",failed)
```
