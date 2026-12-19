```python
from itertools import combinations
from functools import lru_cache
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import gzip, hashlib, threading
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

# Recheck the entire K55-e branch without relying on the unreplayed
# incremental proof from turn 2. Use a single outside vertex y.
# With >=12 outside vertices, one has <=1 planted neighbor (budget 22).
# At order 20 this also works unless every outside vertex has >=2.
# Then >=8 outside vertices have exactly two, and <=6 meet either
# exceptional planted vertex. Some y therefore sees two regulars,
# either on the same shore or on opposite shores.
out=Path(mkdtemp(prefix="sat-k55-complete-",dir=".")).resolve()
start=monotonic()
F=((5,5),(1,1,7),(1,3,5),(3,3,3),(1,1,1,5),(1,1,3,3),
   (1,1,1,1,3),(1,1,1,1,1,1))
modes=set()
for f in F:
    for i,j in ((i,j) for i in range(len(f)) for j in range(len(f)) if i!=j):
        r=tuple(f[h] for h in range(len(f)) if h not in (i,j))
        a,b=f[i],f[j]
        ordinary=[sum(f)-s for s in r]+[sum(f)-a]*(a-1)+[sum(f)-b]*(b-1)
        if max(ordinary,default=0)<=7 and max(sum(f)-a,sum(f)-b)<=8:
            modes.add((a,b,r))
assert all(sum(r)>=3 or r in ((),(1,1)) for a,b,r in modes)
assert all(a+b+sum(r)==8 for a,b,r in modes if r==(1,1))

def check(n, Y):
    y=10; V=tuple(range(n)); A=tuple(range(5)); B=tuple(range(5,10))
    R=tuple(range(10,n)); roots=A[:4]+B[:4]; Y=set(Y)
    rich=len(Y)==2
    P=IDPool(); T=P.id(); cs=[[T]]
    pos={(a,b) for a in A for b in B}-{(4,9)}
    pos.update((z,y) for z in Y)
    neg={(4,9)}|{(z,y) for z in (*A,*B) if z not in Y}
    neg.update((y,z) for z in range(11+7-len(Y),n))
    def edge(u,v):
        assert u!=v
        p=tuple(sorted((u,v)))
        return T if p in pos else -T if p in neg else P.id(('edge',*p))
    def add(c):
        q=set(c)
        if T not in q and not any(-l in q for l in q):
            cs.append(sorted(q-{-T},key=lambda l:(abs(l),l)))
    def bound(ls,k,h):
        ls=list(ls); k-=ls.count(T)
        ls=[l for l in ls if abs(l)!=T]
        if k<=0: return
        if k>len(ls): add([-h]); return
        if k==1: add([-h]+ls); return
        if k==len(ls):
            for l in ls: add([-h,l])
        else:
            for c in CardEnc.atleast(ls,k,vpool=P,encoding=EncType.seqcounter).clauses:
                add([-h]+c)
    @lru_cache(None)
    def threshold(ls,k):
        if ls.count(T)>=k: return T
        if len(ls)-ls.count(-T)<k: return -T
        h=P.id(); bound(ls,k,h); return h
    def ge(ls,k): return threshold(tuple(sorted(ls)),k)
    @lru_cache(None)
    def conjunction(q):
        if -T in q: return -T
        q=tuple(l for l in q if l!=T)
        if not q: return T
        if len(q)==1: return q[0]
        h=P.id()
        for l in q: add([-h,l])
        return h
    def AND(*ls): return conjunction(tuple(sorted(set(ls))))
    for z in V:
        bound([-edge(z,v) for v in V if v!=z],n-8,T)
    if rich:
        for z in R: bound([edge(z,v) for v in (*A,*B)],2,T)
        internal=[edge(u,v) for s in (A,B) for u,v in combinations(s,2)]
        bound([-l for l in internal],len(internal)-1,T)
    for u in range(11,n-1):
        eq=[]
        for z in (y,*A,*B):
            a,b=edge(u,z),edge(u+1,z)
            if a==b: continue
            add([-l for l in eq]+[a,-b])
            t=P.id(); add([-a,-b,t]); add([a,b,t]); eq.append(t)

    @lru_cache(None)
    def twins(u,v):
        h=P.id(); add([-h,edge(u,v)])
        bound([edge(u,z) for z in V if z!=u],7,h)
        for z in V:
            if z in (u,v): continue
            a,b=edge(u,z),edge(v,z)
            add([-h,-a,b]); add([-h,a,-b])
        return h

    def necessary(x,z):
        S=A if x in A else B
        C={w:AND(edge(x,w),edge(z,w)) for w in V if w not in (x,z)}
        C={w:l for w,l in C.items() if l!=-T}
        opts=[edge(x,z),ge([edge(z,w) for w in S if w!=x],2),ge(C.values(),3)]
        for u,v in combinations(C,2):
            opts.append(AND(C[u],C[v],twins(u,v)))
        add(opts)

    def exact(x,z,opts):
        Z=[w for w in V if w not in (x,z)]
        L={}; used={}; bits={}
        for w in Z:
            used[w]=P.id(); bits[w]=[P.id() for _ in range(3)]
            for s in range(6):
                req=([edge(x,w)] if s!=0 else [])+([edge(z,w)] if s!=1 else [])
                if -T in req: continue
                l=P.id(); L[w,s]=l
                for a in req+[used[w]]: add([-l,a])
                for i,b in enumerate(bits[w]): add([-l,b if (s>>i)&1 else -b])
        for u,v in combinations(Z,2):
            stem=[-used[u],-used[v],edge(u,v)]
            for a,b in zip(bits[u],bits[v]):
                add(stem+[a,-b]); add(stem+[-a,b])
        terms=[]
        for a,b,r in sorted(opts):
            terms.append(AND(*(ge([l for (w,j),l in L.items() if j==s],k)
                               for s,k in enumerate((a-1,b-1)+r) if k)))
        add([edge(x,z)]+terms)

    for x in roots:
        if x in Y: continue
        S=set(A if x in A else B); O=set(range(10))-S
        # A K55 witness needs >=2 of S-{x} adjacent to y: >=2 of
        # its opposite supporters are in O, one regular, already seeing S.
        opts=[(a,b,r) for a,b,r in modes
              if (r or len(S&Y)>=2) and sum(r)<=2+len(O&Y)]
        necessary(x,y); exact(x,y,opts)

    tag=f"{n}-"+("none" if not Y else "-".join(map(str,sorted(Y))))
    status=None
    for stage in range(2 if rich else 1):
        if stage:
            for x in roots:
                for z in R[1:]: necessary(x,z)
        with Glucose4(bootstrap_with=cs,with_proof=True) as sol:
            timer=threading.Timer(max(.05,min(32,235-(monotonic()-start))),sol.interrupt)
            timer.start()
            try: status=sol.solve_limited(expect_interrupt=True)
            finally: timer.cancel(); timer.join()
            proof=sol.get_proof() if status is False else None
            print(tag,["star only","all regular/exterior necessary constraints"][stage],
                  "status",status,"vars/clauses",P.top,len(cs),
                  "conflicts",sol.accum_stats()["conflicts"],flush=True)
        if proof is not None: break
    if status is not False: return False
    assert proof and proof[-1].strip()=="0"
    cnf=(f"p cnf {P.top} {len(cs)}\n"+
         "".join(" ".join(map(str,c))+" 0\n" for c in cs)).encode()
    drup=("\n".join(proof)+"\n").encode()
    for ext,raw in (("cnf",cnf),("drup",drup)):
        (out/f"{tag}.{ext}.gz").write_bytes(gzip.compress(raw,compresslevel=2,mtime=0))
    checked=0; consistent=True
    with Minisat22(bootstrap_with=cs) as verifier:
        for line in proof:
            if line.startswith("d "): continue
            c=list(map(int,line.split())); assert c.pop()==0
            if consistent:
                ok,_=verifier.propagate(assumptions=[-l for l in c])
                assert not ok, (tag,checked,c)
                consistent=verifier.add_clause(c,no_return=False)
            checked+=1
    print("RUP verified",tag,checked,"additions; SHA256(uncompressed CNF,DRUP)",
          hashlib.sha256(cnf).hexdigest(),hashlib.sha256(drup).hexdigest(),flush=True)
    return True

# The poor cases at n=24 cover smaller orders by isolated padding;
# no constraint involving a padded vertex is imposed except degree
# and relabeling. The two rich cases are needed only at n=20.
results=[check(n,Y) for n,Y in ((20,(0,1)),(20,(0,5)),(24,()),(24,(0,)),(24,(4,)))]
print("K55-e without K37: all cases independently verified?",all(results),
      "artifacts",out,"elapsed",round(monotonic()-start,2),flush=True)
```
