```python
from pathlib import Path
import sys, tempfile, subprocess

old = Path("/home/runner/work/_temp/w/p9c3_root5_k9fbke95/search.py")
assert old.is_file()
D = old.parent
src = r'''
import search as s
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from pysat.solvers import Solver
from threading import Timer
from time import monotonic
import gzip, json, sys

# Table 8 gives these exact reflective triangle Ramsey numbers.
threshold = {3:5, 4:7, 5:10, 6:12, 7:15, 8:17}

def build(case):
    F, E, nv = s.instance(case)
    # Recover IDs of the inner flags from the deterministic allocation order,
    # rather than making a second set of inner variables.
    last = max(E.values())
    from pysat.formula import IDPool
    from pysat.card import CardEnc, EncType
    pool = IDPool(start_from=last+1)
    def edge(a,b): return E[min(a,b),max(a,b)]
    for v in range(20):
        CardEnc.atmost([edge(v,j) for j in range(20) if j!=v],8,
                       vpool=pool,encoding=EncType.seqcounter)
    def inner(h,i,j,k): return pool.id((h,i,j,k))
    for w in range(1,20):
        for i in range(20-w):
            j=i+w
            for k in range(2,min(9,w+1)+1):
                for h in (0,1):
                    if k<9: inner(h,i,j,k)
    def fresh():
        nonlocal nv
        nv+=1
        return nv
    def add(*xs):
        if any(x is True for x in xs): return
        F.append([x for x in xs if x is not False])
    def neg(x):
        return not x if isinstance(x,bool) else -x

    # out(v,b,h,t): starting at v, can take t red steps alternately
    # outward, the first landing strictly beyond b on side h (0=right).
    # At the second step we must go strictly past v in the other direction.
    @lru_cache(None)
    def out(v,b,h,t):
        if t==0: return True
        space = (19-b,v) if h==0 else (b,19-v)
        if space[0]<(t+1)//2 or space[1]<t//2: return False
        w=b+(1 if h==0 else -1)
        skip=out(v,w,h,t)
        tail=out(w,v,1-h,t-1)
        z=fresh()
        add(neg(skip),z)
        add(edge(v,w),neg(tail),z)
        return z

    for i,j in combinations(range(20),2):
        for k in range(2,min(8,j-i+1)+1):
            add(-inner(0,i,j,k),neg(out(i,j,0,9-k)))
            add(-inner(1,i,j,k),neg(out(j,i,1,9-k)))

    # In any chosen m-subset, Table 8 forces a red P_k in one
    # orientation. Its least possible start must be among the first
    # m-k+1 positions, or its greatest start among the last m-k+1.
    # If each eligible start extends outward on the appropriate side,
    # that subset forces P9. Forbid such a subset by a subsequence DP.
    stats={}
    for k,m in threshold.items():
        before=len(F)
        for i in range(21-m):
            for j in range(i+m-1,20):
                prev=[True]+[False]*m
                for v in range(i,j+1):
                    cur=prev.copy()
                    for r in range(max(1,m-(j-v)),min(m,v-i+1)+1):
                        if prev[r-1] is False: continue
                        tests=[prev[r-1]]
                        if r<=m-k+1: tests.append(out(v,j,0,9-k))
                        if r>=k: tests.append(out(v,i,1,9-k))
                        if any(a is False for a in tests): continue
                        tests=[a for a in tests if a is not True]
                        if r==m:
                            add(*(neg(a) for a in tests))
                            continue
                        if prev[r] is False and len(tests)<=1:
                            cur[r]=tests[0] if tests else True
                        elif prev[r] is not True:
                            z=fresh()
                            add(neg(prev[r]),z)
                            add(*(neg(a) for a in tests),z)
                            cur[r]=z
                    prev=cur
        stats[k]=len(F)-before
    return F,E,nv,stats

def solve(case,sec,name):
    F,E,nv,stats=build(case)
    print("case",case,s.patterns[case],"CNF",nv,len(F),"Ramsey additions",stats,flush=True)
    t=monotonic()
    with Solver(name=name,bootstrap_with=F,with_proof=True) as S:
        alarm=Timer(sec,S.interrupt); alarm.daemon=True; alarm.start()
        try: ans=S.solve_limited(expect_interrupt=True)
        finally: alarm.cancel(); alarm.join()
        print("result",case,name,ans,S.accum_stats(),round(monotonic()-t,2),flush=True)
        if ans is True:
            pos=set(S.get_model())
            blue=[p for p in s.pairs if E[p] in pos]
            counts=s.recount(blue)
            print("BLUE",blue,"recount",counts,flush=True)
            assert counts[2:]==(0,0,0)
            (s.D/"witness.json").write_text(json.dumps(blue))
        if ans is False:
            pr=S.get_proof()
            with gzip.open(s.D/f"strong{case}.proof.gz","wt") as f:
                for line in pr: f.write(line+"\n")
            print("saved proof lines",len(pr),flush=True)
    return ans
if __name__=="__main__":
    solve(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
'''
with tempfile.NamedTemporaryFile(mode="w",suffix=".py",prefix="strong_",dir=D,
                                 delete=False) as f:
    f.write(src)
    script = Path(f.name)
print("Strengthened search:",script,flush=True)
for case in (0,8,11):
    subprocess.run([sys.executable,str(script),str(case),"83","g4"],check=True)
    if (D/"witness.json").exists(): break
```
