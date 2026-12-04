```python
from pathlib import Path
import tempfile

print("Existing local proof/archive files:", sorted(
    p.name for p in Path(".").iterdir()
    if p.is_file() and p.suffix.lower() in {".gz", ".xz", ".zip", ".tar", ".cnf", ".rup", ".drat"}
))
out = Path(tempfile.mkdtemp(prefix="marked_t2_", dir="."))
source = r'''
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from math import comb
from pathlib import Path
from time import monotonic
import gzip, json
from pysat.solvers import Glucose4, Minisat22

ROOT = Path(__file__).resolve().parent
def pairs(xs):
    return combinations(xs, 2)

def layout(K):
    s,d,bit,a,b,c,h = K
    R = tuple(range(1,d+1))
    B = tuple(range(d+1,d+s+3))
    types = (0,)*a + (1,)*b + (2,)*c + (3,)*h
    J = {(B[0], B[1])} if bit else set()
    for v,mask in zip(B[2:], types, strict=True):
        J.update((B[i],v) for i in range(2) if mask & (1<<i))
    return R,B,J

def shards():
    for s in range(4,9):
        for d in range(1,9):
            for bit in (0,1):
                for a in range(s+1):
                    for b in range(s-a+1):
                        for c in range(b,s-a-b+1):
                            K = s,d,bit,a,b,c,s-a-b-c
                            R,B,J = layout(K)
                            deg = [sum(v in e for e in J) for v in B]
                            if J and max(deg)<len(J) and max(deg)<=d and min(deg)>0:
                                yield K

def norm(L):
    L = set(L)
    if 1 in L:
        return None
    L.discard(-1)
    if any(-l in L for l in L):
        return None
    return tuple(sorted(L))

class Formula:
    def __init__(self):
        self.nv = 1
        self.cl = [(1,)]
        self.core = set()
        self.bounds = Counter()
    def new(self):
        self.nv += 1
        return self.nv
    def emit(self,*ls):
        c = norm(ls)
        if c is not None:
            self.cl.append(c)
    def base(self,*ls):
        c = norm(ls)
        if c is not None:
            self.core.add(c)
            self.cl.append(c)
    def bound(self,guard,k,ls):
        # guard implies at least k true input literals.
        self.bounds[guard,k,tuple(sorted(ls))] += 1
        k -= ls.count(1)
        ls = [l for l in ls if abs(l)!=1]
        if k<=0:
            return
        if k>len(ls):
            self.emit(-guard)
            return
        invert = k>len(ls)-k+1
        if invert:
            ls = [-l for l in ls]
            k = len(ls)-k+1
        # T(i,j) means that at least j inputs in the first i are true.
        N = len(ls)
        prev = {}
        for i,l in enumerate(ls,1):
            cur = {}
            for j in range(max(1,k-N+i),min(i,k)+1):
                a = prev.get(j,-1)
                b = 1 if j==1 else prev[j-1]
                if i==1:
                    z = l
                else:
                    z = self.new()
                    # z <=> a or (b and l)
                    self.emit(-z,a,b)
                    self.emit(-z,a,l)
                    self.emit(z,-a)
                    self.emit(z,-b,-l)
                cur[j] = z
            prev = cur
        self.emit(-guard,-prev[k] if invert else prev[k])

def build(K, audit=True):
    s,d,*_ = K
    R,B,J = layout(K)
    V = tuple(range(1+len(R)+len(B)))
    E = tuple(pairs(V))
    covers = [p for p in pairs(B) if all(set(p).intersection(e) for e in J)]
    possible = set().union(*covers)
    g = Formula()
    X = {}
    for u,v in E:
        if u==0:
            x = 1 if v in R else -1
        elif u in B:
            x = 1 if (u,v) in J else -1
        elif v in B and v not in possible:
            x = -1
        else:
            x = g.new()
        X[u,v] = x
    def x(i,j):
        return X[min(i,j),max(i,j)]
    for v in V:
        incident = [x(v,u) for u in V if u!=v]
        g.bound(1,1,incident)
        g.bound(1,len(incident)-d,[-l for l in incident])
    g.bound(1,comb(d+2,2)+1,list(X.values()))
    marks = {}
    for e in E:
        u,v = e
        if X[e]==-1:
            continue
        W = {}
        for w in V:
            if w not in e and x(u,w)!=1 and x(v,w)!=1:
                z = W[w] = g.new()
                g.base(-z,-x(u,w))
                g.base(-z,-x(v,w))
        for i,j in pairs(W):
            g.base(-W[i],-W[j],-x(i,j))
        g.bound(X[e],s,list(W.values()))
        marks[e] = W
    if audit:
        reference(K,g,X,marks)
    return g

def reference(K,g,X,marks):
    # Recover the fixed data without using the generator's cover list.
    s,d,bit,n0,n1,n2,n3 = K
    N = s+d+3
    first = d+1
    B = set(range(first,N))
    J = {e for e,l in X.items() if e[0] in B and l==1}
    assert int((first,first+1) in J)==bit
    actual = []
    for z in range(first+2,N):
        actual.append(int((first,z) in J)+2*int((first+1,z) in J))
    assert actual==[0]*n0+[1]*n1+[2]*n2+[3]*n3
    assert all(u in (first,first+1) for u,v in J)
    independent = [frozenset(C) for C in combinations(sorted(B),s)
                   if not any(u in C and v in C for u,v in J)]
    assert independent
    free = set()
    for (u,v),l in X.items():
        required = None
        if u==0:
            required = 1 if v<=d else -1
        elif u in B:
            required = 1 if (u,v) in J else -1
        elif v in B and all(v in C for C in independent):
            required = -1
        if required is None:
            assert l>1 and l not in free
            free.add(l)
        else:
            assert l==required
    def lit(i,j):
        return X[tuple(sorted((i,j)))]
    core = set()
    bounds = Counter()
    def bound(guard,k,ls):
        bounds[guard,k,tuple(sorted(ls))] += 1
    for v in range(N):
        A = [l for p,l in X.items() if v in p]
        bound(1,1,A)
        bound(1,N-1-d,[-l for l in A])
    bound(1,(d+1)*(d+2)//2+1,X.values())
    assert set(marks)=={e for e,l in X.items() if l!=-1}
    for e,W in marks.items():
        assert set(W)=={w for w in range(N) if w not in e and
                        all(lit(w,v)!=1 for v in e)}
        for z in W.values():
            assert z>1 and z not in free
            free.add(z)
        bound(X[e],s,W.values())
        # Literally inspect every other pair on the marked set plus the endpoints.
        on = [1 if v in e else W.get(v,-1) for v in range(N)]
        for p,l in X.items():
            if p!=e and l!=-1 and on[p[0]]!=-1 and on[p[1]]!=-1:
                c = norm((-on[p[0]],-on[p[1]],-l))
                if c is not None:
                    core.add(c)
    assert core==g.core and bounds==g.bounds

def dimacs(g):
    return ("p cnf %d %d\n"%(g.nv,len(g.cl))+
            "".join(" ".join(map(str,c))+(" " if c else "")+"0\n" for c in g.cl)).encode("ascii")

def read_cnf(blob):
    lines = blob.splitlines()
    p,cnf,nv,nc = lines[0].split()
    assert (p,cnf)==(b"p",b"cnf") and int(nc)==len(lines)-1
    for line in lines[1:]:
        *c,end = map(int,line.split())
        assert end==0 and all(0<abs(l)<=int(nv) for l in c)
        yield c

def check_rup(blob,proof):
    # No CDCL solve calls in this checker. Retaining deletions preserves RUP.
    with Minisat22() as bcp:
        ok = True
        for c in read_cnf(blob):
            if ok:
                ok = bcp.add_clause(c,no_return=False)
        lines = proof.splitlines()
        assert lines and lines[-1]==b"0"
        for i,line in enumerate(lines):
            *c,end = map(int,line.split())
            assert end==0 and 0 not in c
            if ok:
                consistent,_ = bcp.propagate(assumptions=[-l for l in c])
                assert not consistent, ("non-RUP",i,c)
                ok = bcp.add_clause(c,no_return=False)
            if not c:
                assert i+1==len(lines)
        return len(lines)

def run(seconds=210):
    gate = lambda a,b,l,z: ((not z or a or b) and (not z or a or l)
                            and (z or not a) and (z or not b or not l))
    assert all(gate(a,b,l,z)==(z==(a or (b and l)))
               for a,b,l,z in product((False,True),repeat=4))
    Ks = list(shards())
    assert len(set(Ks))==len(Ks)==459
    start = monotonic()
    manifest = ROOT/"manifest.jsonl"
    rows = [json.loads(l) for l in manifest.read_text().splitlines()] if manifest.exists() else []
    assert [r["key"] for r in rows]==[list(k) for k in Ks[:len(rows)]]
    for K in Ks[len(rows):]:
        g = build(K)
        blob = dimacs(g)
        with Glucose4(bootstrap_with=g.cl,with_proof=True) as solver:
            assert solver.solve() is False, ("SAT",K,solver.get_model())
            lines = []
            for line in solver.get_proof() or []:
                if not line.startswith("d "):
                    lines.append(line.strip())
                    if lines[-1]=="0":
                        break
            if not lines or lines[-1]!="0":
                lines.append("0")
        proof = ("\n".join(lines)+"\n").encode("ascii")
        pp = ROOT/("-".join(map(str,K))+".rup.gz")
        pp.write_bytes(gzip.compress(proof,mtime=0))
        regenerated = dimacs(build(K,audit=False))
        assert regenerated==blob
        ppbytes = gzip.decompress(pp.read_bytes())
        steps = check_rup(regenerated,ppbytes)
        row = dict(key=K,vars=g.nv,clauses=len(g.cl),additions=steps,
                   cnf=sha256(regenerated).hexdigest(),rup=sha256(ppbytes).hexdigest())
        with manifest.open("a") as f:
            f.write(json.dumps(row,sort_keys=True,separators=(",",":"))+"\n")
        rows.append(row)
        if len(rows)%50==0:
            print("checked",len(rows),"elapsed",round(monotonic()-start,1),flush=True)
        if monotonic()-start>=seconds:
            break
    print("checked",len(rows),"of",len(Ks),"additions",sum(r["additions"] for r in rows),
          "clauses",sum(r["clauses"] for r in rows),
          "manifest SHA256",sha256(manifest.read_bytes()).hexdigest(),flush=True)

if __name__=="__main__":
    run()
'''
script = out/"audit.py"
script.write_text(source)
print("Generator/checker:", script, flush=True)
import runpy
runpy.run_path(str(script), run_name="__main__")
```
