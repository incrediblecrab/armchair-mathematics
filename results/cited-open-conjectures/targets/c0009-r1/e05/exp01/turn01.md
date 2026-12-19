```python
from pathlib import Path
import tempfile, runpy

work = Path(tempfile.mkdtemp(prefix="p8c4_four_ranks_", dir="."))
print("Artifact directory:", work.resolve(), flush=True)
src = r'''
from itertools import combinations, product
from pathlib import Path
from threading import Timer
import gzip, hashlib, json, time
from pysat.solvers import Glucose4, Minisat22

ROOT = Path(__file__).resolve().parent
N = 24
V = range(N)
R = range(4)
pairs = list(combinations(V, 2))
cases = sorted(t for t in product(range(3,8), repeat=4) if sum(t)==N)
reps = [t for t in cases if t <= t[::-1]]
assert (len(cases),len(reps)) == (35,19)

def formula(m):
    nv = 1
    C = [[1]]
    def var():
        nonlocal nv
        nv += 1
        return nv
    def add(*xs):
        s = set(xs)
        if 1 in s or any(-x in s for x in s):
            return
        C.append(list(dict.fromkeys(x for x in xs if x != -1)))
    def conjunction(x,y):
        if x == -1 or y == -1: return -1
        if x == 1: return y
        if y == 1: return x
        z = var()
        add(-z,x); add(-z,y); add(z,-x,-y)
        return z

    q = [[var() for r in R] for i in V]
    for row in q:
        add(*row)
        for x,y in combinations(row,2): add(-x,-y)

    # P[t,r,k]: at least k occurrences of r among the first t vertices.
    P = {}
    def p(t,r,k):
        if k <= max(0,m[r]-(N-t)): return 1
        if k > min(t,m[r]): return -1
        return P[t,r,k]
    for t in range(1,N+1):
        for r in R:
            x = q[t-1][r]
            for k in range(1,m[r]+2):
                if max(0,m[r]-(N-t)) < k <= min(t,m[r]):
                    P[t,r,k] = var()
                a,b,z = p(t-1,r,k),p(t-1,r,k-1),p(t,r,k)
                add(-a,z); add(-x,-b,z)
                add(-z,a,x); add(-z,a,b)

    # F[t,r,k]: a weakly decreasing subsequence of length k using ranks >=r.
    # Appending all remaining occurrences of r bounds its length.
    F = {}
    def f(t,r,k):
        if k <= 0: return 1
        if k > min(t,7) or r == 4: return -1
        if m[r]==7 or r==3: return p(t,r,k)
        return F[t,r,k]
    for t in range(1,N+1):
        for r in reversed(R):
            for k in range(1,9):
                if k <= min(t,7) and m[r]!=7 and r!=3:
                    F[t,r,k] = var()
                z = f(t,r,k)
                add(-f(t-1,r,k),z)
                add(-f(t,r+1,k),z)
                add(-q[t-1][r],-f(t-1,r,k-1),z)
                add(-z,p(t,r,k-(7-m[r])))

    B = {ij:var() for ij in pairs}
    for (i,j),b in B.items():
        for r in R:
            for s in R:
                if s<=r: add(-q[i][r],-q[j][s],-b)
                elif s==r+2: add(-q[i][r],-q[j][s],b)

    # Boolean products of strictly upper triangular blue adjacency.
    # A three-step product can only be a 1->2->3->4 interface product.
    two = {}
    for i,k in pairs:
        terms = [conjunction(B[i,j],B[j,k]) for j in range(i+1,k)]
        z = -1 if not terms else var()
        for u in terms: add(-u,z)
        if terms: add(-z,*terms)
        two[i,k] = z
    for i,l in pairs:
        terms = []
        for k in range(i+2,l):
            w = conjunction(two[i,k],B[k,l])
            add(-w,-B[i,l])
            terms.append(w)
        add(-q[i][0],-q[l][3],B[i,l],*terms)

    # L_h(i,j) starts at i, then alternates inward inside [i,j];
    # R_h(i,j) starts at j. Removing the first vertex swaps L and R.
    D = {}
    def path(h,side,i,j):
        if j-i+1<h: return -1
        if h==1: return 1
        if h==8: return -1
        return D[h,side,i,j]
    for h in range(2,9):
        for width in range(h-1,N):
            for i in range(N-width):
                j=i+width
                for side in (0,1):
                    if h!=8: D[h,side,i,j]=var()
                    z=path(h,side,i,j)
                    if side==0:
                        old=path(h,0,i,j-1)
                        tail=path(h-1,1,i+1,j)
                    else:
                        old=path(h,1,i+1,j)
                        tail=path(h-1,0,i,j-1)
                    add(-old,z)
                    add(B[i,j],-tail,z)
    return nv,C,q,B

def independently_count(word,interfaces):
    groups=[[i for i in V if word[i]==r] for r in range(4)]
    blue=set()
    for r,rows in enumerate(interfaces):
        for i,row in zip(groups[r],rows,strict=True):
            for j,bit in zip(groups[r+1],row,strict=True):
                if bit=="1":
                    assert i<j
                    blue.add((i,j))
    for i,j in pairs:
        if word[j]-word[i]==2:
            blue.add((i,j))
        elif (word[i],word[j])==(0,3):
            if not any((i,k) in blue and (k,l) in blue and (l,j) in blue
                       for k in groups[1] for l in groups[2]):
                blue.add((i,j))
    perm=(0,7,1,6,2,5,3,4)
    patterns=[[(min(i,j),max(i,j)) for i,j in zip(seq,seq[1:])]
              for seq in (perm,tuple(7-x for x in perm))]
    counts=[0,0]
    for s in combinations(V,8):
        for h,pat in enumerate(patterns):
            counts[h]+=all((s[i],s[j]) not in blue for i,j in pat)
    cycles=sum(all(e in blue for e in ((i,j),(j,k),(k,l),(i,l)))
               for i,j,k,l in combinations(V,4))
    return blue,counts,cycles

def stem(m): return ROOT/("case_"+"".join(map(str,m)))
def solve(m,seconds=10):
    dest=stem(m)
    nv,C,q,B=formula(m)
    t=time.monotonic()
    with Glucose4(bootstrap_with=C,with_proof=True) as s:
        timer=Timer(seconds,s.interrupt)
        timer.daemon=True
        timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join()
        stats=s.accum_stats()
        print(m,"V/C",nv,len(C),"status",ans,"conflicts",stats["conflicts"],
              "seconds",round(time.monotonic()-t,2),flush=True)
        if ans is None: return
        if ans:
            model=set(s.get_model())
            word=[next(r for r in R if q[i][r] in model) for i in V]
            assert tuple(word.count(r) for r in R)==m
            interfaces=[["".join("1" if (i,j) in B and B[i,j] in model else "0"
                                 for j in V if word[j]==r+1)
                         for i in V if word[i]==r] for r in range(3)]
            blue,red,cycles=independently_count(word,interfaces)
            assert blue=={e for e,b in B.items() if b in model}
            assert red==[0,0] and cycles==0
            result=dict(word=[x+1 for x in word],interfaces=interfaces,blue=len(blue),
                        red=red,cycles=cycles,eight_subsets=735471,four_subsets=10626)
            dest.with_suffix(".witness.json").write_text(json.dumps(result))
            print("VERIFIED WITNESS",json.dumps(result),flush=True)
            return True
        proof=s.get_proof() or []
    if not proof or proof[-1].strip()!="0": proof.append("0")
    with gzip.open(dest.with_suffix(".cnf.gz"),"wt") as out:
        print("p cnf",nv,len(C),file=out)
        for c in C: print(*c,0,file=out)
    with gzip.open(dest.with_suffix(".drup.gz"),"wt") as out:
        for line in proof: print(line,file=out)
    return False

def verify(m):
    dest=stem(m)
    nv,C,_,_=formula(m)
    digest=hashlib.sha256()
    checked=0
    with Minisat22(bootstrap_with=C) as check, gzip.open(dest.with_suffix(".drup.gz"),"rt") as inp:
        for line in inp:
            line=line.strip()
            if line.startswith("d "): continue
            atoms=list(map(int,line.split()))
            assert atoms[-1]==0 and 0 not in atoms[:-1]
            c=atoms[:-1]
            ok,_=check.propagate(assumptions=[-x for x in c])
            if ok: raise ValueError(("not RUP",m,checked,c))
            digest.update((" ".join(map(str,atoms))+"\n").encode())
            checked+=1
            if not c: break
            check.add_clause(c)
        else: raise ValueError("no empty clause")
    record=dict(counts=m,checked=checked,sha256=digest.hexdigest())
    dest.with_suffix(".checked.json").write_text(json.dumps(record))
    print("RUP CHECKED",record,flush=True)
'''
(work/"experiment.py").write_text(src)
ns=runpy.run_path(str(work/"experiment.py"))
import time
start=time.monotonic()
for m in ns["reps"]:
    if ns["solve"](m,9) is True:
        break
else:
    for m in ns["reps"]:
        if time.monotonic()-start>235:
            break
        if ns["stem"](m).with_suffix(".drup.gz").exists():
            ns["verify"](m)
```
