```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# For p=28, 2--28 is blue, so q is 1 or 2. If q=2 we may also
# turn 1--28 blue: an AP9 using that edge would continue either
# at a core AP7 start (red to 28), or at 2 followed by an h<28
# in H6 blue to 2, contrary to p=28. Thus one search covers both q.
#
# A = right AP6 starts (maxima) in C; B = left AP7 starts in C.
# Canonical red neighbourhoods in C of 2 and 28 are exactly A,B.
# Vertex 1 needs only right AP8 starts, a subset of A. With 12,
# 1--28 and 2--28 blue, 1 adds no new red-cycle obstruction.
start = monotonic()
end = start + 279
C = range(3,28)
def build():
    e = {ab:i for i,ab in enumerate(combinations(C,2),1)}
    top = T = len(e)+1
    cl = [[T]]
    def var():
        nonlocal top
        top += 1
        return top
    def add(*ls):
        if T not in ls and not any(-a in ls for a in ls):
            cl.append(list(dict.fromkeys(x for x in ls if x != -T)))
    def gate(a,b,c):
        if a==T: return T
        if -T in (b,c) or b==-c: return a
        if b==T: b,c=c,b
        if c==T or b==c:
            if a==-T or a==b: return b
            if a==-b: return T
        z=var()
        add(-a,z); add(-b,-c,z); add(-z,a,b); add(-z,a,c)
        return z
    def cap(xs,k):
        nonlocal top
        k -= xs.count(T)
        xs=[x for x in xs if abs(x)!=T]
        if k<0: add(); return
        if k>=len(xs): return
        enc=CardEnc.atmost(lits=xs,bound=k,top_id=top,encoding=EncType.seqcounter)
        top=max(top,enc.nv); cl.extend(enc.clauses)
    @lru_cache(None)
    def D(left,k,i,j):
        if j-i+1<k: return -T
        if k==1: return T
        if left: return gate(D(True,k,i,j-1),-e[i,j],D(False,k-1,i+1,j))
        return gate(D(False,k,i+1,j),-e[i,j],D(True,k-1,i,j-1))
    A={j:D(False,6,3,j) for j in C}
    B={i:D(True,7,i,27) for i in C}
    for i in C: add(-D(True,9,i,27))
    # 28 itself must belong to H6, i.e. have a blue edge to a
    # left AP5 start. This is tested after normalization.
    add(*(gate(-T,-B[i],D(True,5,i,27)) for i in C))
    ins={ab:var() for ab in combinations(C,2)}
    for a,b,c in combinations(C,3):
        add(-e[a,b],-e[b,c],ins[a,c])
        add(-e[a,c],-e[b,c],-ins[a,b])
        add(-e[a,b],-e[a,c],-ins[b,c])
    for H in (A,B):
        sink={i:var() for i in C}
        for a,b in combinations(C,2):
            add(-H[a],-e[a,b],sink[b])
            add(-H[b],-e[a,b],-sink[a])
        for sign in (-1,1):
            K=[gate(-T,H[i],sign*sink[i]) for i in C]
            cap(K,8)
            # K is a blue clique. On deleting A, no right AP6
            # remains; on deleting B, no left AP7 remains.
            if H is A: cap([gate(-T,k,-B[i]) for i,k in zip(C,K)],6)
            else: cap([gate(-T,k,-A[i]) for i,k in zip(C,K)],5)
    # Necessary red degree bounds inside the AP6-free and AP7-free
    # complements. Each red neighbourhood splits into two blue cliques.
    for H,bound in ((A,5),(B,6)):
        for v in C:
            for sign in (-1,1):
                group=[]
                for u in C:
                    if u==v: continue
                    ab=min(v,u),max(v,u)
                    sink=ins[ab] if v<u else -ins[ab]
                    # The clique property holds even when v is not
                    # in the induced subgraph: only u must lie outside H.
                    member=gate(-T,e[ab],sign*sink)
                    group.append(gate(-T,member,-H[u]))
                cap(group,bound)
    # Sorting thresholds for the number of core vertices in each set.
    def thresholds(H):
        xs=[x for x in H.values() if x != -T]
        cnt=[T]+[-T]*len(xs)
        for x in xs:
            cnt=[T]+[gate(cnt[k],x,cnt[k-1]) for k in range(1,len(cnt))]
        return cnt+[-T]
    ac=thresholds(A); bc=thresholds(B)
    add(ac[8]); add(-ac[17]); add(bc[5]); add(-bc[17])
    D.cache_clear()
    return cl,top,e,ac,bc

def reconstruct(e,model):
    pos=set(model)
    r={ab:x in pos for ab,x in e.items()}
    @lru_cache(None)
    def path(left,k,i,j):
        if j-i+1<k: return False
        if k==1: return True
        if left:
            return path(True,k,i,j-1) or (not r[i,j] and path(False,k-1,i+1,j))
        return path(False,k,i+1,j) or (not r[i,j] and path(True,k-1,i,j-1))
    for i in C:
        r[1,i]=path(False,8,3,i)
        r[2,i]=path(False,6,3,i)
        r[i,28]=path(True,7,i,27)
    r[1,2]=r[1,28]=r[2,28]=False
    V=range(1,29)
    mc=sum(r[a,b] and r[b,c] and r[c,d] and r[a,d] for a,b,c,d in combinations(V,4))
    ap=sum(not(r[a,i] or r[b,i] or r[b,h] or r[c,h] or r[c,g] or r[d,g] or r[d,f] or r[e,f])
           for a,b,c,d,e,f,g,h,i in combinations(V,9))
    rows=[sum(r[i,j]<<(j-i-1) for j in range(i+1,29)) for i in V]
    print("ROWS"," ".join(f"{z:x}" for z in rows),"red,MC4,AP9",sum(r.values()),mc,ap,flush=True)
    assert mc==ap==0

def check(cl,proof,deadline):
    k=0
    with Solver(name='m22',bootstrap_with=cl) as v:
        for line in proof+['0']:
            if line.startswith('d '): continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            ok,_=v.propagate(assumptions=[-u for u in c])
            if ok: return "NOT-RUP",k
            k+=1
            if not c: return "CHECKED-EMPTY",k
            v.add_clause(c)
            if k%1024==0 and monotonic()>deadline: return "CHECK-TIMEOUT",k

base,top,e,ac,bc=build()
print("p=28 core-only CNF, both q:",top,"variables",len(base),"clauses",flush=True)
cases=[(8,None),(16,None),(9,None),(15,None),(10,None),(14,None),
       (11,None),(13,None),(12,None)]
for a,b in cases:
    if monotonic()>end-9: break
    cl=base+[[ac[a]],[-ac[a+1]]]
    if b is not None: cl += [[bc[b]],[-bc[b+1]]]
    with Solver(name="g4",bootstrap_with=cl,with_proof=True) as s:
        timer=Timer(max(1,min(19,end-monotonic()-5)),s.interrupt);timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel();timer.join();s.clear_interrupt()
        print("|A|,|B|",a,b if b is not None else "ANY",
              {True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],
              "conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans:
            reconstruct(e,s.get_model()); break
        if ans is False:
            pr=s.get_proof()
            chk=check(cl,pr,min(end,monotonic()+26))
            ph=sha256()
            for line in pr: ph.update((line+"\n").encode())
            print("audit",chk,"proof",ph.hexdigest(),flush=True)
            del pr
```
