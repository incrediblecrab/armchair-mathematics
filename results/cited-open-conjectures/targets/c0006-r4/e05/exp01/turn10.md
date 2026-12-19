```python
from itertools import combinations, product
from math import comb
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
from threading import Timer
from hashlib import sha256
import gzip
import json
from shutil import copyfileobj
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
out = Path(mkdtemp(prefix="mc4-ap8-certificate-", dir=".")).resolve()
print("Certificate directory:", out, flush=True)

def direct(n, mask):
    red = {e for i,e in enumerate(combinations(range(n),2)) if mask >> i & 1}
    mc = sum(all(e in red for e in ((a,b),(b,c),(c,d),(a,d)))
             for a,b,c,d in combinations(range(n),4))
    ap = sum(not any(e in red for e in ((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)))
             for a,b,c,d,e,f,g,h in combinations(range(n),8))
    return mc, comb(n,4), ap, comb(n,8)

lower = 0x334cb8b85c1f03f03f81fe07fc0ffc0ffe023fffffe011fff19ff808fff87bfc00
control = direct(24,lower)
assert control == (0,10626,0,735471)
print("24-vertex control:",hex(lower),control,flush=True)

# r-edge left-first blue prefixes have at most 25-r slots at maximal
# length r: one per right endpoint for odd r, per left endpoint for even r.
# The total red-degree deficit from 14 therefore cannot exceed eight.
slots = sum(25-r for r in range(1,7))
deficit_bound = 25*14 - 2*(comb(25,2)-slots)
assert (slots,deficit_bound)==(129,8)
assert all(7*s > 13*(25-s) for s in range(25-deficit_bound,26))

# Each saturated triangle has three cores, each paired with two wings of
# size 7-s_i; o vertices are red-adjacent to none of the triangle.
profiles = sorted((o,s) for o in range(26) for s in product(range(1,8),repeat=3)
                  if s==tuple(sorted(s)) and o+sum(14-v for v in s)==25)
assert len(profiles)==11
print("Exhaustive profiles:",profiles,flush=True)

class CNF:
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
    I=CNF()
    V=range(25)
    nxt=3
    def ids(n):
        nonlocal nxt
        v=list(range(nxt,nxt+n))
        nxt+=n
        return v
    core=[[i]+ids(s[i]-1) for i in range(3)]
    P=[ids(7-h) for h in s]
    Q=[ids(7-h) for h in s]
    none=ids(o)
    assert nxt==25
    fixed={}
    def fix(i,j,val):
        if i!=j:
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
        # A smaller maximum matching would give an independent set of
        # size 8 in the cluster, by the bipartite vertex-cover theorem.
        for a,b in zip(P[i],Q[i]):
            fix(a,b,1)
        for v in none:
            fix(v,i,-1)
    pairs=list(combinations(V,2))
    E={}
    for i,j in pairs:
        e=fixed[i,j] if (i,j) in fixed else I.var()
        E[i,j]=E[j,i]=e
    ordered=set()
    for group in [g[1:] for g in core]+P+[none]:
        ordered.update(combinations(group,2))
    O={}
    for i,j in pairs:
        u=1 if (i,j) in ordered else I.var()
        O[i,j]=u; O[j,i]=-u
    S={}
    for i,j in pairs:
        u=I.var()
        S[i,j]=u; S[j,i]=-u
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

    # Actual blue alternating tuples force endpoint flags. Conversely,
    # actual tuple existence assigns the flags in any avoiding colouring.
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

def certify_model(E,O,model):
    pos={v for v in model if v>0}
    val=lambda lit: (abs(lit) in pos)==(lit>0)
    order=sorted(range(25),key=lambda j:sum(val(O[i,j]) for i in range(25) if i!=j))
    mask=sum(1<<p for p,(i,j) in enumerate(combinations(range(25),2))
             if val(E[order[i],order[j]]))
    cnt=direct(25,mask)
    print("25-vertex candidate:",hex(mask),cnt,flush=True)
    assert cnt==(0,12650,0,1081575)
    (out/"witness.txt").write_text(f"{mask:#x}\n{cnt}\n")

def replay(cnf,proof):
    # Reopen the serialized input; the checker receives no solver state.
    with gzip.open(cnf,"rt") as fp:
        p,fmt,nv,nc=fp.readline().split()
        assert (p,fmt)==("p","cnf")
        nv,nc=int(nv),int(nc)
        cs=[]
        for line in fp:
            ls=list(map(int,line.split()))
            assert ls.pop()==0 and all(0<abs(u)<=nv for u in ls)
            cs.append(ls)
        assert len(cs)==nc
    adds=dels=0
    empty=root=False
    digest=sha256()
    with Minisat22(bootstrap_with=cs) as chk,gzip.open(proof,"rb") as fp:
        for line in fp:
            digest.update(line)
            if empty:
                continue
            if line.startswith(b"d "):
                dels+=1
                continue
            q=list(map(int,line.split()))
            assert q and q.pop()==0 and all(0<abs(u)<=nv for u in q)
            if not root:
                consistent,_=chk.propagate(assumptions=[-u for u in q])
                assert not consistent,("non-RUP addition",adds+1,q)
                root=not chk.add_clause(q,no_return=False)
            adds+=1
            empty=not q
    assert empty,"proof ended without a checked empty clause"
    return dict(variables=nv,clauses=nc,rup_additions=adds,
                ignored_deletions=dels,proof_sha256=digest.hexdigest())

def run(o,s):
    tag=f"o{o}-"+"".join(map(str,s))
    I,E,O=build(o,s)
    cnf=out/(tag+".cnf.gz")
    with gzip.open(cnf,"wt",compresslevel=1) as fp:
        fp.write(f"p cnf {I.nv} {len(I.c)}\n")
        fp.writelines(" ".join(map(str,q))+" 0\n" for q in I.c)
    proof=out/(tag+".drup.gz")
    with Glucose4(bootstrap_with=I.c,with_proof=True) as sol:
        timer=Timer(40,sol.interrupt); timer.start()
        try:
            ans=sol.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel(); timer.join()
        if ans is True:
            certify_model(E,O,sol.get_model())
            return {"status":"witness"}
        if ans is None:
            return {"status":"unknown"}
        sol.prfile.seek(0)
        with gzip.open(proof,"wb",compresslevel=1) as fp:
            copyfileobj(sol.prfile,fp)
    del I
    row=replay(cnf,proof)
    row["status"]="checked UNSAT"
    return row

# Finish the one outstanding certificate first, then retain and replay
# every other profile in the same directory with no per-proof cutoff.
last=(0,(3,7,7))
manifest={"lower_mask":hex(lower),"lower_counts":control,"profiles":{}}
for o,s in [last]+[p for p in reversed(profiles) if p!=last]:
    if monotonic()-start>282:
        print("Time guard: bundle incomplete",flush=True)
        break
    row=run(o,s)
    tag=f"o{o}-"+"".join(map(str,s))
    manifest["profiles"][tag]=row
    (out/"manifest.json").write_text(json.dumps(manifest,sort_keys=True,indent=2)+"\n")
    print(tag,row,"elapsed",round(monotonic()-start,1),flush=True)
    if row["status"]=="witness":
        break

rows=manifest["profiles"].values()
if len(rows)==len(profiles) and all(r["status"]=="checked UNSAT" for r in rows):
    print("CERTIFIED: all 11 profiles refuted;",
          sum(r["rup_additions"] for r in rows),"checked RUP additions.",
          "R_ord(MC4,AP8)=25. Manifest SHA256:",
          sha256((out/"manifest.json").read_bytes()).hexdigest(),flush=True)
```
