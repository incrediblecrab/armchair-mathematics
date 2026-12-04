```python
from pathlib import Path
import subprocess, sys, tempfile

work = Path(tempfile.mkdtemp(prefix="mc4-ap8-", dir=".")).resolve()
program = work / "experiment.py"
program.write_text(r'''
from itertools import combinations
from pathlib import Path
import hashlib, sys, time
from pysat.solvers import Glucose3, Minisat22

def edge(i,j):
    return (i,j) if i<j else (j,i)

def path(v):
    a,b,c,d,e,f,g,h = v
    return ((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e))

def operations(o,i):
    return (("TR"[o%2],o+1,i), ("LB"[i%2],o,i+1))

def group(e,op):
    return e[1] if op in "TB" else e[0]

def reconstruct_test(n):
    edges = set(combinations(range(n),2))
    stats = [0,0]
    def visit(s,o,i,history):
        if o+i == 6:
            stats[0] += 1
            for anchor in s:
                chain = [anchor]
                for op,removed in reversed(history):
                    outer = op in "TR"
                    end = chain[0] if outer else chain[-1]
                    new = removed[group(end,op)]
                    if outer:
                        chain.insert(0,new)
                    else:
                        chain.append(new)
                v = sorted({x for e in chain for x in e})
                assert len(v)==8 and tuple(chain)==path(v)
                assert all(e in original for e in chain)
                stats[1] += 1
            return
        for op,oo,ii in operations(o,i):
            removed = {}
            for e in sorted(s,reverse=op in "RB"):
                removed.setdefault(group(e,op),e)
            assert len(removed)<=n-1-o-i
            visit(s-set(removed.values()),oo,ii,history+[(op,removed)])
    for missing in [None]+sorted(edges):
        original = edges-{missing}
        visit(original,0,0,[])
    print("explicit reconstruction",n,"graph-schedules",stats[0],
          "surviving anchors checked",stats[1],flush=True)

class Formula:
    def __init__(self,n):
        self.n=n
        self.nv=0
        self.C=[]
        self.T=self.var()
        self.F=-self.T
        self.C.append([self.T])
        self.gates={}
        self.E={e:self.var() for e in combinations(range(n),2)}
        self.lines={}
        for op in "TRLB":
            lines={}
            for e in sorted(self.E,reverse=op in "RB"):
                lines.setdefault(group(e,op),[]).append(e)
            self.lines[op]=list(lines.values())

    def var(self):
        self.nv+=1
        return self.nv

    def AND(self,a,b):
        if a==self.F or b==self.F or a==-b: return self.F
        if a==self.T or a==b: return b
        if b==self.T: return a
        k=(a,b) if a<b else (b,a)
        if k not in self.gates:
            z=self.var()
            self.gates[k]=z
            self.C.extend(([-z,a],[-z,b],[z,-a,-b]))
        return self.gates[k]

    def OR(self,a,b):
        return -self.AND(-a,-b)

    def step(self,S,op,unrestricted=False):
        result={}
        occupied=[]
        for line in self.lines[op]:
            prefix=self.F
            for e in line:
                old=S.get(e,self.F)
                # The unrestricted path DP needs an original blue edge here,
                # not an edge that survived the preceding peels.
                z=self.AND(self.E[e] if unrestricted else old,prefix)
                if z!=self.F: result[e]=z
                prefix=self.OR(prefix,old)
            if prefix!=self.F: occupied.append(prefix)
        return result,occupied

    def schedules(self,budget):
        probe=[]
        def rec(S,o,i,counts):
            if o+i==6:
                if budget is None:
                    probe.extend(S.values())
                else:
                    self.C.extend([-z] for z in S.values())
                    if budget:
                        self.C.append([counts[-1]])
                return
            for op,oo,ii in operations(o,i):
                child,occupied=self.step(S,op)
                assert len(occupied)==self.n-1-o-i
                h=counts
                if budget is not None:
                    for present in occupied:
                        if budget==0:
                            self.C.append([present])
                        else:
                            self.C.append([present,-h[-1]])
                            h=[self.OR(h[t], self.AND(-present,h[t-1])
                                       if t else -present) for t in range(budget)]
                rec(child,oo,ii,h)
        rec(self.E,0,0,[self.F]*(budget or 0))
        if budget is None:
            self.C.append(sorted(set(probe)))

    def unary(self,x,cap):
        if len(x)<=1: return list(x)
        mid=len(x)//2
        a=self.unary(x[:mid],cap)
        b=self.unary(x[mid:],cap)
        c=[self.var() for _ in range(min(cap,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                k=i+j
                if 1<=k<=len(c):
                    self.C.append(([-a[i-1]] if i else [])+
                                  ([-b[j-1]] if j else [])+[c[k-1]])
                if k<len(c):
                    self.C.append(([a[i]] if i<len(a) else [])+
                                  ([b[j]] if j<len(b) else [])+[-c[k]])
        self.C.extend([-v,u] for u,v in zip(c,c[1:]))
        return c

    def ramsey(self,m):
        n=self.n
        B=lambda i,j:self.E[edge(i,j)]
        for a,b,c,d in combinations(range(n),4):
            self.C.append([B(a,b),B(b,c),B(c,d),B(a,d)])
        S=self.E
        for op in "TRTRTR":
            S,_=self.step(S,op,unrestricted=True)
        self.C.extend([-z] for z in S.values())

        # A red edge admits an orientation whose open clockwise arc has
        # no red two-edge detour. Both orientations are available to choose.
        A={(i,j):self.var() for i in range(n) for j in range(n) if i!=j}
        for (i,j),x in self.E.items():
            p,q=A[i,j],A[j,i]
            self.C.extend(([x,p,q],[-p,-q],[-p,-x],[-q,-x]))
        for (i,j),p in A.items():
            for t in range(1,(j-i)%n):
                k=(i+t)%n
                self.C.append([-p,B(i,k),B(k,j)])
        D=2*m-250
        excess=[]
        for i in range(n):
            js=[j for j in range(n) if j!=i]
            # In- and out-neighbours are each a blue clique.
            for arcs in ([A[i,j] for j in js],[A[j,i] for j in js]):
                self.C.append([-self.unary(arcs,8)[7]])
            h=self.unary([B(i,j) for j in js],11+D)
            self.C.extend(([h[9]],[-h[10+D]]))
            excess.extend(h[10:10+D])
        h=self.unary(excess,D+1)
        self.C.extend(([h[D-1]],[-h[D]]))
        # With empty leaves, m is exactly 129 minus the number of missed
        # groups on EACH schedule. No edge-colour units are supplied.
        self.schedules(129-m)

def rup(C,proof):
    with Minisat22() as check:
        for c in C:
            if not check.add_clause(c,no_return=False):
                return 0
        used=0
        for line in [*proof,"0"]:
            t=line.split()
            if not t or t[0]=="d": continue
            assert t[-1]=="0"
            c=list(map(int,t[:-1]))
            ok,_=check.propagate(assumptions=[-x for x in c])
            if ok:
                raise RuntimeError(f"unverified RUP addition {used+1}: {c[:20]}")
            used+=1
            if not c or not check.add_clause(c,no_return=False):
                return used
    raise RuntimeError("no checked contradiction")

def recount(f,model,m):
    positive={x for x in model if x>0}
    blue={e for e,x in f.E.items() if x in positive}
    assert len(blue)==m
    bits="".join("0" if e in blue else "1" for e in sorted(f.E))
    print("candidate red=1 lex MSB-first",f"{int(bits,2):075x}",flush=True)
    redcycles=sum(not any(e in blue for e in ((a,b),(b,c),(c,d),(a,d)))
                  for a,b,c,d in combinations(range(25),4))
    bluepaths=sum(all(e in blue for e in path(v)) for v in combinations(range(25),8))
    print("independent counts",len(blue),redcycles,"/ 12650",bluepaths,"/ 1081575",flush=True)
    assert redcycles==bluepaths==0

def run(tag,limit):
    small=tag.startswith("small")
    n=int(tag[5:]) if small else 25
    f=Formula(n)
    if small:
        reconstruct_test(n)
        for v in combinations(range(n),8):
            f.C.append([-f.E[e] for e in path(v)])
        # Search over ALL ordered graphs for an AP8-free graph with a
        # survivor on even one schedule, using direct path clauses.
        f.schedules(None)
    else:
        f.ramsey(int(tag))
    digest=hashlib.sha256()
    for c in f.C:
        digest.update((" ".join(map(str,c))+" 0\n").encode())
    print(tag,"variables",f.nv,"clauses",len(f.C),"base-sha256",digest.hexdigest(),flush=True)
    with Glucose3(bootstrap_with=f.C,with_proof=True) as solver:
        solver.conf_budget(limit)
        ans=solver.solve_limited()
        print(tag,"solver",ans,"conflicts",solver.accum_stats()["conflicts"],flush=True)
        if ans is None: return
        if ans:
            if small: raise AssertionError("small survivor without AP8")
            recount(f,solver.get_model(),int(tag))
            return
        proof=solver.get_proof() or []
    p=Path(__file__).with_name(tag+".drup")
    data=("\n".join(proof)+"\n").encode()
    p.write_bytes(data)
    used=rup(f.C,proof)
    print(tag,"PROOF-CHECKED UNSAT; RUP additions through contradiction",used,
          "proof-sha256",hashlib.sha256(data).hexdigest(),flush=True)

if __name__=="__main__":
    run(sys.argv[1],int(sys.argv[2]))
''', encoding="ascii")

print("reusable experiment:",program,flush=True)
for tag, conflicts, seconds in [
    ("small8",20000,12), ("small9",30000,20),
    ("129",45000,84), ("128",35000,81), ("127",35000,81)
]:
    try:
        proc=subprocess.run([sys.executable,"-u",str(program),tag,str(conflicts)],timeout=seconds)
    except subprocess.TimeoutExpired:
        print(tag,"timed out; no exclusion claimed",flush=True)
        continue
    if proc.returncode:
        print(tag,"failed; no exclusion claimed",flush=True)
        break
```
