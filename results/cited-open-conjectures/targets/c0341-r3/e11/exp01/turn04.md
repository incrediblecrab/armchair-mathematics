```python
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from fractions import Fraction as F
from math import lcm
import numpy as np
from scipy.optimize import linprog

lib="""111251234643211 111252123543211 111253212443211 111254321143213 111254321165431 111341234532121 111343212143214 112151235632112 112152124532112 112153211232134 112153211254312 112153211265421 112241235532111 112243211154313 112263211354311 112621235132115 113141236532121 113142121232145 113143212165412 114641231532151 121262112454211 121331245421121 122142111243134 122162113443112 123131245421121 131362121454121""".split()
k=5; M=11; g=13
E=[(i,(i+1)%5) for i in range(5)]+[(j,i) for j in (5,6) for i in range(5)]
faces=[(j,i,(i+1)%5) for j in (5,6) for i in range(5)]
def mat(n,sub):
    return np.array([[int(all((m>>v)&1 for v in u)) for m in range(1<<n)] for u in sub],dtype=np.int64)
def exact_feasible(H,b,U,d):
    res=linprog(np.zeros(H.shape[1]),A_eq=H,b_eq=b,A_ub=U,b_ub=d,bounds=(0,None),method="highs")
    if not res.success: return None
    for cap in (5040,1000000,10**9):
        x=[F(float(z)).limit_denominator(cap) for z in res.x]
        D=lcm(*(q.denominator for q in x))
        dtype=object if D*M*100>2**62 else np.int64
        y=np.array([int(q*D) for q in x],dtype=dtype)
        if min(y)>=0 and np.array_equal(H@y,np.asarray(b,dtype=dtype)*D) and np.all(U@y<=np.asarray(d,dtype=dtype)*D):
            return D,tuple((i,int(v)) for i,v in enumerate(y) if v)
    raise ArithmeticError("floating solution not certified")
base=mat(7,[()]+[(v,) for v in range(7)])
J=mat(7,E); U=np.vstack((J,-J))
limits=[np.array([min(k,k+1-int(q)) for q in s]+[-max(0,k-int(q)) for q in s]) for s in lib]
ordered=defaultdict(set)
Hm={}
for i,s in enumerate(lib):
    labels=dict(zip(map(frozenset,E),map(int,s)))
    for f in faces:
        for t in permutations(f):
            pairs=list(combinations(t,2))
            sig=tuple(labels[frozenset(e)] for e in pairs)
            if sig!=tuple(sorted(sig)):continue
            ordered[sig].add((i,t))
            if t not in Hm:Hm[t]=np.vstack((base,mat(7,pairs+[t])))
# Output from turn 2 gives one additional certified fractional law per face
# type, valid for every orientation and all ten faces simultaneously.
rp={1:F(4),2:F(22,7),3:F(5,2),4:F(38,21),5:F(1),6:F(0)}
rt=dict(zip([(1,1,2),(1,2,3),(1,3,4),(1,4,5),(1,5,6),(2,2,4),
             (2,3,5),(2,4,6),(2,5,5),(3,3,6),(3,4,5),(4,4,4)],
            map(F,["65/21","33/14","5/3","20/21","0","3/2","71/84","0","1/168","0","3/14","5/21"])))
safe={}; calls=passed=0; denhist=Counter()
for sig,instances in sorted(ordered.items()):
    laws=[]
    for a,b,c in product(*(range(max(0,k-q),min(k,k+1-q)+1) for q in sig)):
        lo=max(0,a+b-k,a+c-k,b+c-k)
        hi=min(a,b,c,M-3*k+a+b+c)
        for t3 in range(lo,hi+1):
            law=(a,b,c,t3)
            for h,t in sorted(instances):
                calls+=1
                cert=exact_feasible(Hm[t],np.array([M]+[k]*7+list(law)),U,limits[h])
                if cert is None:break
                passed+=1;denhist[cert[0]]+=1
            else:laws.append(law)
    before=len(laws)
    laws.append(tuple(rp[q] for q in sig)+(rt[sig],))
    safe[sig]=list(dict.fromkeys(laws))
    print("face",sig,"oriented instances",len(instances),"universally extendable integral laws found",before,flush=True)
print("individual projection calls",calls,"exact positive certificates",passed,"denominators",sorted(denhist.items()),flush=True)
# For each K4 center independently allow the convex hull of safe face laws.
# Unattachable faces impose no trace restrictions.
E4=list(combinations(range(4),2)); Fs=list(combinations(range(4),3))
perms=[tuple(E4.index(tuple(sorted((p[i],p[j])))) for i,j in E4) for p in permutations(range(4))]
B4=mat(4,[()]+[(i,) for i in range(4)])
P4=mat(4,E4)
Q4=np.vstack((P4,-P4))
def k4test(w):
    labels=dict(zip(map(frozenset,E4),w)); H=[dict((j,int(x)) for j,x in enumerate(r) if x) for r in B4];rhs=[M]+[k]*4
    n=16; arity=0
    for f in Fs:
        for t in permutations(f):
            pairs=list(combinations(t,2))
            sig=tuple(labels[frozenset(e)] for e in pairs)
            if sig==tuple(sorted(sig)):break
        if sig not in safe:continue
        laws=safe[sig];C=mat(4,pairs+[t]);arity+=1
        H.append({n+j:1 for j in range(len(laws))});rhs.append(1)
        for r,l in zip(C,range(4)):
            terms={j:int(a) for j,a in enumerate(r) if a}
            for j,law in enumerate(laws):terms[n+j]=-F(law[l])
            den=lcm(*(F(a).denominator for a in terms.values()))
            H.append({j:int(a*den) for j,a in terms.items()});rhs.append(0)
        n+=len(laws)
    A=np.zeros((len(H),n),dtype=np.int64)
    for i,terms in enumerate(H):
        for j,a in terms.items():A[i,j]=a
    U=np.zeros((12,n),dtype=np.int64);U[:,:16]=Q4
    d=np.array([min(k,k+1-q) for q in w]+[-max(0,k-q) for q in w])
    return arity,exact_feasible(A,np.array(rhs),U,d)
fail=[];counts=Counter();sample=None
for w in product(range(1,7),repeat=6):
    if any(w>tuple(w[j] for j in p) for p in perms):continue
    a=dict(zip(E4,w))
    ts=[sorted(a[e] for e in combinations(f,2)) for f in Fs]
    if any(c>a+b or a+b+c>g for a,b,c in ts):continue
    ar,cert=k4test(w)
    counts[ar,cert is not None]+=1
    if cert is None:fail.append(w)
    elif w==(1,1,3,2,2,4):
        sample=(cert[0],[(j,v) for j,v in cert[1] if j<16])
print("K4 census (number attachable faces, exact common extension found):",sorted(counts.items()))
print("sample center (denominator, mask numerators)",sample)
print("unresolved K4 profiles",len(fail),fail[:60])
```
