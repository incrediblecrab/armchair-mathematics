```python
import os, sys, tempfile, subprocess
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="dd41-word-"))
print("Artifact directory:", work, flush=True)
(work / "test.py").write_text(r'''
import sys, hashlib, shutil
from pathlib import Path
from pysat.solvers import Solver
from pysat.formula import CNF
from functools import lru_cache

class Circuit:
    def __init__(self):
        self.nv = 1
        self.cl = [[1]]  # literal 1 is true
        self.cache = {}
    def var(self):
        self.nv += 1
        return self.nv
    def gate(self, key, clauses):
        if key not in self.cache:
            v = self.var()
            self.cache[key] = v
            self.cl.extend(clauses(v))
        return self.cache[key]
    def AND(self, x, y):
        if x == -1 or y == -1 or x == -y: return -1
        if x == 1 or x == y: return y
        if y == 1: return x
        x, y = sorted((x, y))
        return self.gate(('a',x,y), lambda v: [[-v,x],[-v,y],[v,-x,-y]])
    def XOR(self, x, y):
        if x == y: return -1
        if x == -y: return 1
        if abs(x) == 1: return -y if x == 1 else y
        if abs(y) == 1: return -x if y == 1 else x
        neg = (x < 0) != (y < 0)
        x, y = sorted((abs(x),abs(y)))
        v = self.gate(('x',x,y), lambda v: [[-x,-y,-v],[x,y,-v],[-x,y,v],[x,-y,v]])
        return -v if neg else v
    def mux(self, s, t, f):
        if s < 0: return self.mux(-s, f, t)
        if s == 1 or t == f: return t
        if t == -1: return self.AND(-s,f)
        if f == -1: return self.AND(s,t)
        if t == 1: return -self.AND(-s,-f)
        if f == 1: return -self.AND(s,-t)
        if t == -f: return -self.XOR(s,t)
        return self.gate(('m',s,t,f), lambda v: [[-s,-t,v],[-s,t,-v],[s,-f,v],[s,f,-v]])

def encode(n):
    c = Circuit()
    def word():
        # A nonconstant minimum starts at the beginning of a longest zero run.
        r = [-1] + [c.var() for _ in range(n-1)]
        x = [r[0]] + [c.XOR(p,q) for p,q in zip(r,r[1:])]
        c.cl.append([x[-1]])
        return r,x

    a,x = word()
    b,y = word()
    pref = [1]
    diff = [c.XOR(p,q) for p,q in zip(a,b)]
    for i in range(n):
        c.cl.append([-pref[-1], -a[i], b[i]])
        pref.append(c.AND(pref[-1], -diff[i]))
    c.cl.append([-pref[-1]])  # a < b

    witnesses = [[] for _ in range(n)]
    for r,w in ((a,x),(b,y)):
        for s in range(1,n):
            d = [c.XOR(w[t],w[(s+t)%n]) for t in range(n)]
            eq = [1]
            for t in range(n):
                # At the first differing word bit, the smaller word has rank bit 0.
                c.cl.append([-eq[-1], -d[t], -r[t]])
                eq.append(c.AND(eq[-1], -d[t]))
            if r is b: continue

            tail = [-1]*(n+1)
            for t in reversed(range(n)):
                tail[t] = c.mux(d[t], -a[t], tail[t+1])

            for i in range(n):
                j = (i-s)%n
                l,h = sorted((i,j))
                # Flipping x[i] toggles the mismatch indicators at l,h only.
                # At positions >= i the reference rank bit also changes sign.
                v = c.mux(d[h], tail[h+1], -a[h])
                for t in range(h-1,l,-1):
                    v = c.mux(d[t], -a[t] if t >= i else a[t], v)
                v = c.mux(d[l], v, -a[l] if l == i else a[l])
                # If an earlier mismatch exists it favors unmodified A, by minimality.
                witnesses[i].append(c.AND(eq[l],v))

    suffix_le = 1  # complement of a's suffix <= b's suffix, empty suffix first
    for i in reversed(range(n)):
        # With a[i]=0 the flip is upward. It lies <=b if the earlier
        # prefix already differs, or if b[i]=1 and the suffix comparison holds.
        c.cl.append([a[i],pref[i]] + witnesses[i])
        c.cl.append([a[i],-b[i],-suffix_le] + witnesses[i])
        suffix_le = c.mux(diff[i],suffix_le,b[i])
    return c,a,b

def gray(t): return t ^ (t>>1)

def rank(x):
    v = 0
    while x:
        v ^= x
        x >>= 1
    return v

def rotations(x,n):
    mask = (1<<n)-1
    return [((x<<s)&mask) | (x>>(n-s)) for s in range(n)]

def first(t,n):
    return min(map(rank,rotations(gray(t),n))) == t

def flip_ranks(a,n):
    return [a^((1<<(n-i))-1) for i in range(n)]

def fixed(bits,v):
    return [p if (v>>(len(bits)-1-i))&1 else -p for i,p in enumerate(bits)]

def differential_control():
    n = 8
    c,a,b = encode(n)
    words = [t for t in range(1<<n) if gray(t) not in (0,(1<<n)-1) and first(t,n)]
    yes = []
    with Solver(name='g4', bootstrap_with=c.cl) as sl:
        for u in words:
            ff = [r for r in flip_ranks(u,n) if u < r and first(r,n)]
            for v in words:
                expected = u<v and not any(r<=v for r in ff)
                got = sl.solve(assumptions=fixed(a,u)+fixed(b,v))
                assert got == expected, (u,v,expected,got)
                if got: yes.append((u,v))
    assert (30,34) in yes
    print("Encoding control: all",len(words)**2,"fixed canonical rank pairs agree at n=8;",len(yes),"SAT pairs",flush=True)

def certificate(a,b,n):
    assert first(a,n) and first(b,n) and a<b
    flips = [r for r in flip_ranks(a,n) if a<r<=b]
    assert all(not first(r,n) for r in flips)
    print("Witness ranks:",a,b,"; in-interval displayed flips:",flips,flush=True)
    mask = (1<<n)-1
    excluded = 0
    blocks = 0
    with open("gap.txt","w") as out:
        def search(p,k):
            nonlocal excluded,blocks
            lo,hi = p<<(n-k), ((p+1)<<(n-k))-1
            L,H = max(lo,a+1),min(hi,b)
            if L>H: return None
            # A strict comparison on known prefix bits excludes this entire block.
            for s in range(1,k):
                m = (1<<(k-s))-1
                rp = (p&m) ^ (m if (p>>(k-s))&1 else 0)
                if rp < (p>>s): break
            else:
                if k<n:
                    left = search(2*p,k+1)
                    return left if left is not None else search(2*p+1,k+1)
                rr = list(map(rank,rotations(gray(p),n)))
                if min(rr)==p: return p
                s = rr.index(min(rr))
            print(L,H,s,file=out)
            excluded += H-L+1
            blocks += 1
            return None
        S = search(0,0)
    assert S is not None and excluded == S-a-1
    A,Z = gray(a),gray(S)
    ds = [(A^v).bit_count() for v in rotations(Z,n)]
    assert ds[0]>1
    print("Consecutive displayed words:",format(A,f'0{n}b'),format(Z,f'0{n}b'))
    print("Ranks:",a,S,"rotation ranks:",list(map(rank,rotations(A,n))),list(map(rank,rotations(Z,n))))
    print("Excluded ranks:",excluded,"certified by",blocks,"(inclusive lo,hi,left shift) rows in gap.txt")
    if blocks<=80: print(Path("gap.txt").read_text())
    print("Displayed distance:",ds[0],"minimum rotational distance:",min(ds),"at shift",ds.index(min(ds)))

def solve():
    differential_control()
    n = 41
    c,a,b = encode(n)
    db = CNF(from_clauses=c.cl)
    db.to_file("word41.cnf")
    print("Unrestricted displayed-word instance:",c.nv,"variables,",len(c.cl),"clauses",flush=True)
    with Solver(name="g4",bootstrap_with=c.cl,with_proof=True) as sl:
        result = sl.solve()
        print("SAT result:",result,sl.accum_stats(),flush=True)
        if result:
            m = set(sl.get_model())
            value = lambda bits: sum((p in m)<<(n-i-1) for i,p in enumerate(bits))
            u,v = value(a),value(b)
            Path("witness.txt").write_text(f"{u} {v}\n")
            certificate(u,v,n)
        else:
            with open("word41.drat","wb") as out:
                sl.prfile.seek(0)
                shutil.copyfileobj(sl.prfile,out)
            for name in ("word41.cnf","word41.drat"):
                with open(name,"rb") as f: print(name,Path(name).stat().st_size,hashlib.file_digest(f,"sha256").hexdigest(),flush=True)

def check():
    # Separate solver implementation; require reverse unit propagation for
    # every used addition. Ignoring deletions is sound for RUP.
    with Solver(name="m22",bootstrap_with=CNF(from_file="word41.cnf").clauses) as v:
        count = 0
        with open("word41.drat","rb") as f:
            for line in f:
                if line.startswith((b"d",b"c")) or not line.strip(): continue
                q = list(map(int,line.split()))
                assert q.pop()==0
                ok,_ = v.propagate(assumptions=[-p for p in q])
                if ok: raise ValueError(("not RUP",count+1,q))
                count += 1
                if not q or not v.add_clause(q,no_return=False):
                    print("INDEPENDENTLY VERIFIED UNSAT: root contradiction after",count,"RUP additions",flush=True)
                    return
        assert not v.propagate()[0], "no certified root contradiction"
        print("INDEPENDENTLY VERIFIED UNSAT after",count,"RUP additions",flush=True)

if __name__=="__main__":
    (check if sys.argv[1]=="check" else solve)()
''')

for phase, limit in (("solve",175),("check",100)):
    if phase == "check" and not (work/"word41.drat").exists():
        break
    try:
        p = subprocess.run([sys.executable,"-u","test.py",phase],cwd=work,timeout=limit)
        if p.returncode:
            print(phase,"exited with status",p.returncode,flush=True)
            break
    except subprocess.TimeoutExpired:
        print(phase,"timed out after",limit,"seconds; timeout is not an UNSAT certificate.",flush=True)
        break
```
