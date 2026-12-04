```python
from itertools import combinations, permutations, product, islice
from functools import cache
from collections import Counter
import ctypes as C, ctypes.util, hashlib, time
import numpy as np

def tabs(a,b,c):
    n=len(c)
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return
    def rows(i,u,prev,T):
        if i==n:
            yield T
            return
        L=c[i]-a[i]
        cap=[b[j]-u[j] for j in range(i+1)]
        for j in range(1,i+1): cap[j]=min(cap[j],u[j-1]-u[j])
        lim=[L]*(i+1)
        if i:
            lim[0]=a[i-1]-a[i]
            for j in range(1,i+1): lim[j]=lim[j-1]+prev[j-1]
        suf=[0]*(i+2)
        for j in reversed(range(i+1)): suf[j]=suf[j+1]+cap[j]
        def fill(j,left,row):
            if j==i+1:
                if not left:
                    v=tuple(x+y for x,y in zip(u,row))+u[i+1:]
                    yield from rows(i+1,v,row,T+(row,))
                return
            for z in range(max(0,left-suf[j+1]),1+min(left,cap[j],lim[j]-L+left)):
                yield from fill(j+1,left-z,row+(z,))
        yield from fill(0,L,())
    yield from rows(0,(0,)*n,(),())

def count(t,cap=None):
    return sum(1 for _ in islice(tabs(*t),cap))
def triple(g):
    a,b,c=(tuple(sum(g[i+j:i+4]) for j in range(5)) for i in (0,4,8))
    s=sum(a)+sum(b)+sum(c)
    assert s%5==0
    return a,b,tuple(s//5-x for x in reversed(c))

def horn():
    H=set()
    for r in range(1,5):
        sets=list(combinations(range(5),r))
        p={I:tuple(x-i for i,x in reversed(list(enumerate(I)))) for I in sets}
        w={I:tuple(5*sum(x<j for x in I)-r*j for j in range(1,5)) for I in sets}
        for I,J,K in product(sets,repeat=3):
            if count((p[I],p[J],p[K]),2)==1:
                H.add(w[I]+w[J]+w[tuple(4-x for x in reversed(K))])
    return sorted(H)

def orbit(g):
    b=[tuple(g[i:i+4]) for i in (0,4,8)]
    return {sum(p,()) for a in (b,[x[::-1] for x in b]) for p in permutations(a)}

@cache
def blocks(s):
    return [(i,j,k,s-i-j-k) for i in range(1,s-2)
            for j in range(1,s-i-1) for k in range(1,s-i-j)]
def canonical_grade(s):
    for a0 in range(4,s-7):
        for b0 in range(4,s-a0-3):
            for a,b,c in product(blocks(a0),blocks(b0),blocks(s-a0-b0)):
                if not a<=b<=c or (a,b,c)>tuple(sorted((a[::-1],b[::-1],c[::-1]))): continue
                g=a+b+c
                if sum((1+i%4)*x for i,x in enumerate(g))%5==0: yield g

start=time.monotonic()
H=horn(); assert len(H)==142
HN=np.array(H,dtype=np.int32)
def slacks(X):
    V=X@HN.T
    assert np.all(V%5==0)
    return np.concatenate((X,V//5),axis=1)
pts=[]; pointslacks=[]; reps=[]; hhist=Counter()
for s in range(12,23):
    gs=list(canonical_grade(s))
    if not gs: continue
    sl=slacks(np.array(gs,dtype=np.int32))
    alive=np.all(sl>=1,axis=1)
    for y in pointslacks:
        alive &= ~np.all(sl>=y,axis=1)
    for idx in np.flatnonzero(alive):
        g=gs[idx]; reps.append(g)
        oo=sorted(orbit(g))
        vals=[count(triple(u)) for u in oo]
        assert min(vals)==max(vals)
        hhist.update(vals)
        if vals[0]<=3:
            t=triple(g)
            print("small candidate",t,list(tabs(*t)),
                  [count(tuple(tuple(M*x for x in p) for p in t)) for M in range(2,8)],flush=True)
        pts.extend(oo); pointslacks.extend(slacks(np.array(oo,dtype=np.int32)))
print("seeded minimal boundaries",len(pts),"orbits",len(reps),"exact H1 histogram",sorted(hhist.items()),
      "digest",hashlib.sha256(repr(sorted(pts)).encode()).hexdigest(),flush=True)
assert len(set(pts))==len(pts) and (1,)*12 in pts

# Exhaustion on unbounded lattice cones. A point not dominating the all-ones
# generator has a Horn slack strictly below its value at all ones. Split by
# that slack and use the exact symmetry orbit of its Horn normal.
P,S=C.c_void_p,C.c_char_p
z3=C.CDLL(ctypes.util.find_library("z3"))
def bind(name,r,*args):
    f=getattr(z3,"Z3_"+name); f.argtypes=args; f.restype=r
    return f
cfg=bind("mk_config",P); ctx=bind("mk_context",P,P)
delcfg=bind("del_config",None,P); done=bind("del_context",None,P)
evalz=bind("eval_smtlib2_string",S,P,S)
def form(row):
    terms=[f"x{i}" if a==1 else f"(- x{i})" if a==-1 else f"(* {a} x{i})"
           for i,a in enumerate(map(int,row)) if a]
    return "0" if not terms else terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"

# Lattice coordinates x_1,...,x_11 are the corresponding gaps. Solve for
# gap 0 modulo 5 using x_0; all Horn slacks are integral in these coordinates.
D=np.eye(12,dtype=np.int32)
D[0,0]=5
for j in range(1,12):
    a=(-(1+j%4))%5
    D[0,j]=a if 2*a<=5 else a-5
assert np.all((HN@D)%5==0)
A=np.concatenate((D,HN@D//5),axis=0)
forms=list(map(form,A))
N="".join(f"(declare-const x{i} Int)" for i in range(12))
base=N+"".join(f"(assert (>= {f} 1))" for f in forms)
PS=np.array(pointslacks)
sone=slacks(np.ones((1,12),dtype=np.int32))[0]
hset=set(H)
classes=[]
while hset:
    h=min(hset); group=orbit(h)
    assert group<=hset
    classes.append((H.index(h)+12,len(group))); hset-=group
print("unbounded exhaustion Horn orbits",[(size,int(sone[j])) for j,size in classes],flush=True)

def branch(j,v,timeout):
    conf=cfg(); z=ctx(conf); delcfg(conf)
    def run(q): return evalz(z,q.encode()).decode().strip()
    try:
        use=PS[PS[:,j]<=v]
        clauses=[]
        for y in use:
            terms=[f"(< {forms[i]} {int(y[i])})" for i in np.flatnonzero(y>1) if i!=j]
            clauses.append("(assert "+("(or "+" ".join(terms)+")" if terms else "false")+")")
        init=run(f"(set-option :timeout {timeout})"+base+f"(assert (= {forms[j]} {v}))"+"".join(clauses))
        assert not init,init
        res=run("(check-sat)")
        if res=="sat":
            return res,len(use),run("(get-value ("+" ".join(f"x{i}" for i in range(12))+"))")
        return res,len(use),""
    finally:
        done(z)

results=Counter(); unresolved=[]
for j,size in classes:
    for v in range(1,int(sone[j])):
        if time.monotonic()-start>235:
            unresolved.append((j,v,"time budget")); continue
        st=time.monotonic()
        result,k,wit=branch(j,v,4000)
        results[result]+=1
        if result!="unsat": unresolved.append((j,v,wit or result))
        print("Horn class",j-12,"size",size,"slack",v,"relevant generators",k,
              result,wit,"seconds",round(time.monotonic()-st,2),flush=True)
print("partition-size-unbounded branch results",dict(results),"unresolved",unresolved,
      "seconds",round(time.monotonic()-start,2),flush=True)
```
