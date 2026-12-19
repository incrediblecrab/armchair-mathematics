```python
from itertools import combinations, permutations
from math import comb
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
from time import monotonic
from hashlib import file_digest
from shutil import copyfileobj
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
out = Path(mkdtemp(prefix="mc4-ap8-triangle-", dir=".")).resolve()
print("Artifacts:", out, flush=True)

# Every avoider has a red triangle all three of whose vertices have degree 14.
# Indeed >=17 vertices are saturated (sum of red degree deficits <=8).
# If their induced graph were triangle-free, each would have <=7 red
# neighbours there, a blue clique. Their >=7*17 red incidences to the
# other vertices exceed the latter's capacity of at most 8*13.
#
# For such a triangle, core i consists of the common red neighbours of
# the other two anchors, including anchor i. It is contained in two
# blue directional-neighbourhood cliques of size 7. The respective
# complements of the core in these cliques are private wings P_i,Q_i.
# A wing member has just one red neighbour among the three anchors.
# If o vertices see no anchor in red, the three core sizes sum to 17+o.
# Within each cluster the only possible red edges are between P and Q.
# These have a perfect matching: otherwise Konig's theorem gives a
# blue independent-of-red set larger than 7 in that cluster.
profiles = [(o,s) for o in range(5)
            for s in combinations(range(3,10),3)
            for s in [(s[0],s[1]-1,s[2]-2)]
            if sum(s)==17+o and min(s)>=3+o and max(s)<=7]
print("Exhaustive unordered triangle profiles (isolates, core sizes):",profiles,flush=True)
assert len(profiles)==11

class Instance:
    def __init__(self):
        self.nv=1
        self.c=[[1]]
    def var(self):
        self.nv+=1
        return self.nv
    def add(self,*lits):
        if 1 in lits:
            return
        s={v for v in lits if v!=-1}
        if not any(-u in s for u in s):
            self.c.append(list(dict.fromkeys(v for v in lits if v!=-1)))
    def conj(self,p,q):
        if p==-1 or q==-1 or p==-q:
            return -1
        if p==1 or q==p:
            return q
        if q==1:
            return p
        z=self.var()
        self.add(-p,-q,z); self.add(-z,p); self.add(-z,q)
        return z
    def total(self,ls,k):
        ones=ls.count(1)
        if ones>=k:
            return [1]*k
        if ones or -1 in ls:
            return [1]*ones+self.total([p for p in ls if abs(p)>1],k-ones)
        if len(ls)<=1:
            return list(ls)
        h=len(ls)//2
        a=self.total(ls[:h],k); b=self.total(ls[h:],k)
        z=[self.var() for _ in range(min(k,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                t=i+j
                if 1<=t<=len(z):
                    self.add(*([-a[i-1]] if i else []),*([-b[j-1]] if j else []),z[t-1])
                if t<len(z):
                    self.add(*([a[i]] if i<len(a) else []),
                             *([b[j]] if j<len(b) else []),-z[t])
        return z

def build(o,s):
    I=Instance()
    V=range(25)
    nxt=3
    def ids(n):
        nonlocal nxt
        z=list(range(nxt,nxt+n))
        nxt+=n
        return z
    core=[[i]+ids(s[i]-1) for i in range(3)]
    P=[ids(7-h) for h in s]
    Q=[ids(7-h) for h in s]
    none=ids(o)
    assert nxt==25
    fixed={}
    def fix(i,j,val):
        if i==j:
            return
        e=tuple(sorted((i,j)))
        assert fixed.get(e,val)==val
        fixed[e]=val
    for i in range(3):
        for j in range(3):
            for v in core[i]:
                fix(v,j,1 if j!=i else -1)
            for v in P[i]:
                fix(v,j,1 if j==(i+1)%3 else -1)
            for v in Q[i]:
                fix(v,j,1 if j==(i+2)%3 else -1)
        for group in (core[i]+P[i],core[i]+Q[i]):
            for a,b in combinations(group,2):
                fix(a,b,-1)
        for a,b in zip(P[i],Q[i]):
            fix(a,b,1)
        for v in none:
            fix(v,i,-1)
    pairs=list(combinations(V,2))
    E={}
    for i,j in pairs:
        e=fixed[i,j] if (i,j) in fixed else I.var()
        E[i,j]=E[j,i]=e
    # Label indistinguishable vertices in increasing linear order. Wing
    # matching labels sort P only: sorting Q as well would lose solutions.
    ordered=set()
    for group in [g[1:] for g in core]+P+[none]:
        ordered.update(combinations(group,2))
    O={}
    for i,j in pairs:
        u=1 if (i,j) in ordered else I.var()
        O[i,j]=u; O[j,i]=-u
    S={}
    for i,j in pairs:
        z=I.var()
        S[i,j]=z; S[j,i]=-z
    # S_ij is the choice of open clockwise arc on which all common red
    # neighbours of i,j lie. Opposite-arc common neighbours are an MC4.
    for a,b,c in combinations(V,3):
        ab,bc,ca=O[a,b],O[b,c],O[c,a]
        I.add(-ab,-bc,-ca); I.add(ab,bc,ca)
        cyc=I.var()
        for u,v in ((ab,bc),(bc,ca),(ca,ab)):
            I.add(-u,-v,cyc); I.add(u,v,-cyc)
        for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
            g,h=E[i,k],E[j,k]
            I.add(-g,-h,-cyc,-S[i,j])
            I.add(-g,-h,cyc,S[i,j])
    # On a red ij, direction i->j means its common neighbours are on
    # the j->i arc. The wing of core i has the same direction at its
    # sole red anchor as the edge between that anchor and anchor i.
    for i in range(3):
        for j,wing in (((i+1)%3,P[i]),((i+2)%3,Q[i])):
            for v in wing:
                I.add(-S[j,i],S[j,v]); I.add(S[j,i],-S[j,v])
    deficit=[]
    for i in V:
        for sign in (-1,1):
            z=I.total([I.conj(E[i,j],sign*S[i,j]) for j in V if j!=i],8)
            if len(z)>=8:
                I.add(-z[7])
            deficit.extend(-u for u in (z+[-1]*7)[:7])
    z=I.total(deficit,9)
    if len(z)>=9:
        I.add(-z[8])
    for i in range(3):
        for g in (core[i]+P[i],core[i]+Q[i]):
            for v in V:
                if v not in g:
                    I.add(*(E[v,w] for w in g))

    # Order is a variable, not a prescribed layout. F_t(i,j) uses
    # exact extrema i<j; deleting the first extremum reverses orientation.
    old={(i,j):I.conj(-E[i,j],O[i,j]) for i in V for j in V if i!=j}
    for t in range(3,9):
        cur={}
        for i in V:
            for j in V:
                if i==j:
                    continue
                if E[i,j]==1 or O[i,j]==-1:
                    cur[i,j]=-1
                    continue
                terms=[]
                for h in V:
                    if h==i or h==j:
                        continue
                    u,v=(old[h,j],O[i,h]) if t%2==0 else (old[i,h],O[h,j])
                    if u!=-1 and v!=-1:
                        terms.append((u,v))
                f=cur[i,j]=I.var() if terms and t<8 else -1
                for u,v in terms:
                    I.add(-u,-v,E[i,j],f)
        old=cur
    return I,E,O

def counts(E,O,pos):
    val=lambda lit: (abs(lit) in pos)==(lit>0)
    order=sorted(range(25),key=lambda j:sum(val(O[i,j]) for i in range(25) if i!=j))
    red={e for e in combinations(range(25),2) if val(E[order[e[0]],order[e[1]]])}
    mask=sum(1<<p for p,e in enumerate(combinations(range(25),2)) if e in red)
    mc=sum(all(e in red for e in ((a,b),(b,c),(c,d),(a,d)))
           for a,b,c,d in combinations(range(25),4))
    ap=sum(not any(e in red for e in ((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)))
           for a,b,c,d,e,f,g,h in combinations(range(25),8))
    print("Linear mask",hex(mask),"MC4",mc,"/",comb(25,4),"AP8",ap,"/",comb(25,8),flush=True)
    assert mc==ap==0
    (out/"witness.txt").write_text(f"{mask:#x}\n{mc} {ap}\n")

def trial(o,s,budget):
    I,E,O=build(o,s)
    tag=f"o{o}-"+"".join(map(str,s))
    print(tag,"variables",I.nv,"clauses",len(I.c),flush=True)
    with Glucose4(bootstrap_with=I.c,with_proof=True) as sol:
        timer=Timer(budget,sol.interrupt); timer.start()
        try:
            ans=sol.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel(); timer.join()
        print(tag,ans,"conflicts",sol.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,1),flush=True)
        if ans is None:
            return "unknown"
        if ans:
            counts(E,O,{v for v in sol.get_model() if v>0})
            return "witness"
        path=out/(tag+".drup")
        sol.prfile.seek(0)
        with path.open("wb") as fp:
            copyfileobj(sol.prfile,fp)
    with (out/(tag+".cnf")).open("w") as fp:
        fp.write(f"p cnf {I.nv} {len(I.c)}\n")
        for cl in I.c:
            fp.write(" ".join(map(str,cl))+" 0\n")
    adds=0
    deadline=min(start+284,monotonic()+35)
    with Minisat22(bootstrap_with=I.c) as chk,path.open("rb") as fp:
        root=False
        for line in fp:
            if line.startswith(b"d "):
                continue
            q=list(map(int,line.split()))
            assert q and q.pop()==0
            if not root:
                ok,_=chk.propagate(assumptions=[-u for u in q])
                assert not ok,("non-RUP",tag,adds,q)
                root=not chk.add_clause(q,no_return=False)
            adds+=1
            if not q:
                with path.open("rb") as pf:
                    digest=file_digest(pf,"sha256").hexdigest()
                print(tag,"CHECKED",adds,"RUP additions; SHA256",digest,flush=True)
                return "checked"
            if adds%2000==0 and monotonic()>deadline:
                break
    print(tag,"incomplete proof check at",adds,flush=True)
    return "unchecked"

res={}
for o,s in sorted(profiles,reverse=True):
    remaining=start+266-monotonic()
    if remaining<3:
        break
    res[o,s]=trial(o,s,min(15,remaining))
    if res[o,s]=="witness":
        break
print("Saturated-triangle profile results:",res,flush=True)
```
