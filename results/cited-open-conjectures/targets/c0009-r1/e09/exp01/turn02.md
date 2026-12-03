```python
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import subprocess, sys

work = Path("p10_outer_326062gw").resolve()
assert (work / "outer.py").is_file()
program = r'''
from outer import encode, witnesses
from itertools import combinations
from pathlib import Path
from pysat.solvers import Solver
import hashlib, json, sys, time

def inspect_model():
    data = json.loads(Path("blue.model.json").read_text())
    bits = data["blue_bits_lex"]
    blue = {p for p,b in zip(combinations(range(22),2), bits, strict=True) if b == "1"}
    middle = {p for p in blue if 0 < p[0] and p[1] < 21}
    # L_i = i and R_i = 20+i are blue-edge variables for 0i and i21.
    constraints = {}
    for i,j in sorted(middle):
        for offset in (0,20):
            constraints[-(offset+i), -(offset+j)] = ("blue triangle", i,j, offset)
    for i in range(1,21):
        constraints[-i,-(20+i)] = ("blue triangle", 0,i,21)
    order = [0,9,1,8,2,7,3,6,4,5]
    for r,S in witnesses(range(22),10,middle | {(0,21)}):
        path = [S[i if not r else 9-i] for i in order]
        needed = []
        for u,v in zip(path,path[1:]):
            i,j = sorted((u,v))
            if i == 0:
                needed.append(j)
            elif j == 21:
                needed.append(20+i)
        assert needed
        constraints.setdefault(tuple(sorted(needed)), ("red path",path))
    def unsat(C):
        with Solver(name="m22", bootstrap_with=C) as s:
            return not s.solve()
    for side in ("left","right","joint"):
        C = [c for c in constraints if side == "joint" or
             all((abs(x) <= 20) == (side == "left") for x in c)]
        bad = unsat(C)
        print(side, "extension clauses",len(C),"UNSAT" if bad else "SAT",flush=True)
        if bad:
            for c in C.copy():
                trial = [d for d in C if d != c]
                if unsat(trial):
                    C = trial
            print("irreducible obstruction", [(c,constraints[c]) for c in C],flush=True)

def build(case):
    n,C,E = encode(case)
    if case == "blue":
        L = {i:n+i for i in range(1,21)}
        R = {i:n+20+i for i in range(1,21)}
        n += 40
        # Recover interval flag IDs in exactly the generator's order.
        top = len(E)
        D,F = {},{}
        for k in range(2,10):
            for span in range(k-1,20):
                for i in range(1,21-span):
                    j = i+span
                    D[k,i,j], F[k,i,j] = top+1,top+2
                    top += 2
        assert top == n-40
        for i in L:
            C.append([-L[i],-R[i]])
            if i >= 9:
                C.append([-F[9,1,i],L[i]])
            if i <= 12:
                C.append([-D[9,i,20],R[i]])
        for (i,j),e in E.items():
            C.extend(([-e,-L[i],-L[j]], [-e,-R[i],-R[j]]))
            # The outer vertex can be SECOND, not just first.
            # j,0,i,... has a reflected 8-tail starting at i.
            if i >= 8:
                C.append([-F[8,1,i],L[i],L[j]])
            # i,21,j,... has a direct 8-tail starting at j.
            if j <= 13:
                C.append([-D[8,j,20],R[i],R[j]])
    return n,C,E

def run(case):
    n,C,E = build(case)
    print(case, n, len(C), flush=True)
    t = time.monotonic()
    with Solver(name="cadical195", bootstrap_with=C) as s:
        s.conf_budget(1800000)
        ans = s.solve_limited()
        print(case, {None:"UNKNOWN",False:"UNSAT (unchecked)",True:"SAT"}[ans],
              s.accum_stats(),round(time.monotonic()-t,2),flush=True)
        if ans is True:
            if case == "red":
                from outer import recount
                recount(case,E,s.get_model())
                return
            pos = {x for x in s.get_model() if x>0}
            blue = {(0,21)} | {p for p,x in E.items() if x in pos}
            blue.update((0,i) for i in range(1,21) if n-40+i in pos)
            blue.update((i,21) for i in range(1,21) if n-20+i in pos)
            counts = [0,0,0]
            for r,S in witnesses(range(22),10,blue):
                counts[r] += 1
            counts[2] = sum((i,j) in blue and (j,k) in blue and (i,k) in blue
                            for i,j,k in combinations(range(22),3))
            bits = ''.join(str(int(p in blue)) for p in combinations(range(22),2))
            print("counts",counts,"blue_bits_lex",bits,flush=True)
            Path("corrected-blue.model.json").write_text(json.dumps([counts,bits]))
            assert counts == [0,0,0]

if __name__ == "__main__":
    if sys.argv[1] == "inspect":
        inspect_model()
    else:
        run(sys.argv[1])
'''
(work/"extensions.py").write_text(program)
def run(arg):
    try:
        p = subprocess.run([sys.executable,"-u","extensions.py",arg], cwd=work,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=252)
        return p.stdout.decode() + f"exit {p.returncode}"
    except subprocess.TimeoutExpired as e:
        return (e.stdout or b"").decode() + arg + " wall limit; UNKNOWN"
with ThreadPoolExecutor(max_workers=3) as pool:
    for output in pool.map(run, ("inspect","red","blue")):
        print(output,flush=True)
```
