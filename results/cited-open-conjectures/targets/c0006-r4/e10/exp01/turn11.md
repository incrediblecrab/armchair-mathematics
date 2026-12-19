```python
from pathlib import Path
import tempfile, subprocess, sys

p = Path(tempfile.mkdtemp(prefix="marked-checked-"))
strong7 = Path("/tmp/marked-rank-slots-mq51nbhb/full.cnf")
oldbuild = Path("/tmp/marked-compact-m7-smngmqm6/build.py")
minimal = Path("/tmp/marked-minimal-proof-enbfpwoo/run.py")
assert strong7.is_file() and oldbuild.is_file() and minimal.is_file()

# Combine the compact clique/degree constraints with the minimal model's
# exact rank and hole constraints. Use explicit type multiplicities as well.
s = oldbuild.read_text()
s = s.replace("m=7;n=5*m+3;t=2*m+2", "m=6;n=5*m+3;t=2*m+2")
s = s.replace("assert slack==6", "assert slack==2")
part = minimal.read_text()
ranks = part[part.index("rr,cc={},{}"):part.index("# No cut-profile pruning")]
ranks = ranks.replace("F.extend(", "cnf.extend(")
ranks = ranks.replace('b=ID(("edge",i,j))', 'b=ID(("blue",i,j))')
ranks = ranks.replace("c=compatible(j,a)", "c=inside(j,blue[a])")
ranks = ranks.replace('("row",i,j,h)', '("er",i,j,h)')
ranks = ranks.replace('("col",i,j,h)', '("ec",i,j,h)')
ranks = ranks.replace("equiv(z,", "exact_gate(z,")
extra = '''
def exact_gate(z,u,v,b):
    add(-u,z);add(-v,-b,z);add(-z,u,v);add(-z,u,b)
for a in range(8):
    cnf.extend(CardEnc.atmost([row[a] for row in W],bound=cap[a],vpool=P,
                              encoding=EncType.seqcounter).clauses)
'''
s = s.replace("folder=Path(sys.argv[1])", extra + ranks + "\nfolder=Path(sys.argv[1])")
(p/"build6.py").write_text(s)
subprocess.run([sys.executable,str(p/"build6.py"),str(p)],check=True,timeout=25)

worker = r'''
from pathlib import Path
from pysat.solvers import Solver
from pysat.formula import CNF
import hashlib, sys, time
directory=Path(sys.argv[1]); m=int(sys.argv[2]); filename=Path(sys.argv[3])
F=CNF(from_file=str(filename))
sha=lambda b:hashlib.sha256(b).hexdigest()
print("m, CNF sha256:",m,sha(filename.read_bytes()),flush=True)
proofpath=directory/f"{m}.drat"
with Solver(name="cadical195",bootstrap_with=F.clauses,with_proof=True) as s:
    start=time.monotonic()
    ans=s.solve()
    print("m, satisfiable, conflicts, seconds:",m,ans,s.accum_stats()["conflicts"],
          round(time.monotonic()-start,1),flush=True)
    if ans: raise RuntimeError("Disagreement with earlier split search")
    proof=s.get_proof()
if not proof or proof[-1].strip()!="0": proof.append("0")
raw=("\n".join(proof)+"\n").encode()
proofpath.write_bytes(raw)
print("m, proof lines, proof bytes, SHA256:",m,len(proof),len(raw),sha(raw),flush=True)
del raw
# Keeping all earlier clauses makes unit propagation at least as strong.
# An accepted addition is therefore implied by the original CNF, regardless
# of whether the producer itself used RUP, RAT or simplification.
with Solver(name="m22",bootstrap_with=F.clauses) as chk:
    checked=0; empty=False
    for line in proof:
        if line.startswith("d "):continue
        vs=list(map(int,line.split()))
        assert vs[-1]==0
        cl=vs[:-1]
        ok,_=chk.propagate(assumptions=[-x for x in cl])
        if ok:
            print("m, first addition not verified by RUP, clause:",m,checked+1,cl[:30],
                  flush=True)
            break
        chk.add_clause(cl)
        checked+=1
        if not cl:
            empty=True
            break
    print("m, RUP additions verified, reached contradiction, total seconds:",
          m,checked,empty,round(time.monotonic()-start,1),flush=True)
'''
(p/"check.py").write_text(worker)
print("certificate directory:",p,flush=True)
for m,f,secs in [(7,strong7,128),(6,p/"model.cnf",128)]:
    try:
        subprocess.run([sys.executable,str(p/"check.py"),str(p),str(m),str(f)],
                       check=True,timeout=secs)
    except subprocess.TimeoutExpired:
        print("m",m,"time limit; no new checked conclusion",flush=True)
```
