```python
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
from time import monotonic
from shutil import copyfileobj
from hashlib import file_digest
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
out = Path(mkdtemp(prefix="mc4-ap8-slack-", dir=".")).resolve()
print("Artifacts:", out, flush=True)
n = 25
hint = 0x334cb8b85c1f03f03f81fe07fc0ffc0ffe023fffffe011fff19ff808fff87bfc00
x = {e:i for i,e in enumerate(combinations(range(n),2),1)}
C = [[-x[a,b],-x[b,c],-x[c,d],-x[a,d]]
     for a,b,c,d in combinations(range(n),4)]
nv = len(x)

def fresh():
    global nv
    nv += 1
    return nv

def AND(*ls):
    if len(ls)==1:
        return ls[0]
    z = fresh()
    C.extend([[-z,u] for u in ls])
    C.append([z,*[-u for u in ls]])
    return z

def OR(*ls):
    return -AND(*[-u for u in ls])

def total(ls,cap):
    # Exact unary thresholds 1,...,cap, with both directions at every merge.
    if len(ls)<=1:
        return list(ls)
    h = len(ls)//2
    a,b = total(ls[:h],cap),total(ls[h:],cap)
    c = [fresh() for _ in range(min(cap,len(a)+len(b)))]
    for i in range(len(a)+1):
        for j in range(len(b)+1):
            t = i+j
            if 1<=t<=len(c):
                C.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[c[t-1]])
            if t<len(c):
                C.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-c[t]])
    return c

# For a chord ij, its common red neighbours cannot occur on both open arcs.
# Direct a red ij forward if there is an outside common neighbour, backward
# if there is an inside one; when neither exists either direction works.
# Each red triangle is cyclically oriented. Thus each directed neighbourhood
# is a blue clique, hence has size <=7. Total red degree deficit is 350-2e_R.
inc = [[] for _ in range(n)]
outg = [[] for _ in range(n)]
for (i,j),e in x.items():
    s = fresh()
    for k in range(i+1,j):
        C.append([-x[i,k],-x[k,j],s])
    for k in range(i):
        C.append([-x[k,i],-x[k,j],-s])
    for k in range(j+1,n):
        C.append([-x[i,k],-x[j,k],-s])
    if j==i+1:
        C.append([-s])
    if (i,j)==(0,n-1):
        C.append([s])
    f,b = AND(e,-s),AND(e,s)
    C.append([-e,f,b])
    outg[i].append(f); inc[j].append(f)
    outg[j].append(b); inc[i].append(b)

defbits = []
for ls in inc+outg:
    u = total(ls,8)
    C.append([-u[7]])
    defbits.extend(-v for v in u[:7])
deficit = total(defbits,9)
C.append([-deficit[8]])

# Z[r,i,j]: ij is the final edge of an outside-in left-first blue prefix
# of r edges. Previous edge is earlier in its column for even r, farther
# right in its row for odd r. Seven edges are exactly the forbidden AP8.
Z = {1:{e:-v for e,v in x.items()}}
slots = {}
for r in range(1,7):
    cur = Z[r]
    nxt = {}
    lo,hi = r//2, n-1-(r-1)//2
    groups = ([[(i,j) for i in range(lo,j)] for j in range(lo+1,hi+1)] if r%2 else
              [[(i,j) for j in range(hi,i,-1)] for i in range(lo,hi)])
    for idx,group in enumerate(groups):
        slots[r,idx] = group
        prior = None
        for edge in group:
            if prior is not None:
                if r==6:
                    C.append([x[edge],-prior])
                else:
                    nxt[edge] = AND(-x[edge],prior)
            prior = cur[edge] if prior is None else OR(prior,cur[edge])
    if r<6:
        Z[r+1] = nxt

# Assign each blue edge to its GREATEST reachable r. At each r, at most one
# such edge per group: a preceding r-reachable edge makes any subsequent
# blue edge (r+1)-reachable. There are 24+23+22+21+20+19 = 129 slots.
larger = {}
classes = {}
for r in range(6,0,-1):
    for e,u in Z[r].items():
        if e not in larger:
            classes[r,e] = larger[e] = u
        else:
            old = larger[e]
            classes[r,e] = AND(u,-old)
            larger[e] = OR(old,u)
missing = []
for (r,idx),group in slots.items():
    ls = [classes[r,e] for e in group]
    missing.append(-OR(*ls))
    # Make the slot capacity explicit, even though prefix reachability implies it.
    for a,b in combinations(ls,2):
        C.append([-a,-b])
assert len(missing)==129
miss = total(missing,5)
C.append([-miss[4]])

# If m slots are empty, e_B=129-m and e_R=171+m.
# The sum of the 50 directional deficits is therefore exactly 8-2m.
def exact_units(bits,h):
    return ([bits[h-1]] if h else [])+([-bits[h]] if h<len(bits) else [])
for m in range(5):
    guard = [-p for p in exact_units(miss,m)]
    for u in exact_units(deficit,8-2*m):
        C.append([*guard,u])

# Anchored inward flags and the previous checked local thresholds. Flags can
# be asserted on every interval reaching its threshold, without fixing edges.
F,D = {},{}
bounds = {2:4,3:7,4:11,5:14,6:18,7:21}
for t in range(2,9):
    left = t%2==0
    for w in range(t,n+1):
        for i in range(n-w+1):
            j = i+w-1
            q = -x[i,j]
            if t>2:
                q = AND(q,F[t-1,i+1,j] if left else F[t-1,i,j-1])
            f = F[t,i,j] = (q if w==t else
                OR(q,F[t,i,j-1] if left else F[t,i+1,j]))
            d = D[t,i,j] = (f if w==t else
                OR(f,D[t,i+1,j] if left else D[t,i,j-1]))
            if w==bounds.get(t):
                C.append([d])
            if w>t:
                C.append([-(D[t,i,j-1] if left else D[t,i+1,j]),d])
C.append([-D[8,0,n-1]])

def write_cnf(path,units):
    with path.open("w") as fp:
        fp.write(f"p cnf {nv} {len(C)+len(units)}\n")
        for cl in C:
            fp.write(" ".join(map(str,cl))+" 0\n")
        for u in units:
            fp.write(f"{u} 0\n")

def certify(pos):
    mask = sum(1<<(v-1) for v in x.values() if v in pos)
    red = {e for i,e in enumerate(combinations(range(n),2)) if mask>>i&1}
    mc = sum(all(e in red for e in ((a,b),(b,c),(c,d),(a,d)))
             for a,b,c,d in combinations(range(n),4))
    ap = sum(not any(e in red for e in ((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)))
             for a,b,c,d,e,f,g,h in combinations(range(n),8))
    print("25-vertex mask",hex(mask),"red edges",len(red),
          "MC4",mc,"/",comb(n,4),"blue AP8",ap,"/",comb(n,8),flush=True)
    assert mc==ap==0
    (out/"witness.txt").write_text(f"{mask:#x}\n{mc} {ap}\n")

def run(tag,units,budget):
    cl = C+[[v] for v in units]
    with Glucose4(bootstrap_with=cl,with_proof=True) as s:
        s.set_phases([x[e] if hint>>i&1 else -x[e]
                      for i,e in enumerate(combinations(range(24),2))])
        timer = Timer(budget,s.interrupt)
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print(tag,ans,"conflicts",s.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,1),flush=True)
        if ans is None:
            return "unknown"
        if ans:
            certify({v for v in s.get_model() if v>0})
            return "sat"
        trace = out/(tag+".drup")
        s.prfile.seek(0)
        with trace.open("wb") as fp:
            copyfileobj(s.prfile,fp)
    write_cnf(out/(tag+".cnf"),units)
    deadline = min(start+286,monotonic()+35)
    adds = 0
    with Minisat22(bootstrap_with=cl) as chk,trace.open("rb") as fp:
        root = False
        for line in fp:
            if line.startswith(b"d "):
                continue
            q = list(map(int,line.split()))
            assert q and q.pop()==0
            if not root:
                ok,_ = chk.propagate(assumptions=[-u for u in q])
                assert not ok,("non-RUP",tag,adds,q)
                root = not chk.add_clause(q,no_return=False)
            adds += 1
            if not q:
                with trace.open("rb") as h:
                    sha = file_digest(h,"sha256").hexdigest()
                print(tag,"CHECKED through empty;",adds,"additions; SHA256",sha,flush=True)
                return "checked"
            if adds%3000==0 and monotonic()>deadline:
                break
    print(tag,"proof retained; only",adds,"additions checked",flush=True)
    return "unchecked"

print("Unrestricted instance:",nv,"variables",len(C),"clauses; red edges 171..175,",
      "at least 17 vertices of red degree 14",flush=True)
res = {}
for m in (4,0,3,1,2):
    remaining = start+263-monotonic()
    if remaining<3:
        break
    res[m] = run(f"missing{m}",exact_units(miss,m)+exact_units(deficit,8-2*m),
                 min(32,remaining))
    if res[m]=="sat":
        break
print("Exhaustive red-edge-count split (key = red edges minus 171):",res,flush=True)
```
