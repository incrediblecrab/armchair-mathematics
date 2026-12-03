```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
from threading import Timer
from time import monotonic
import gzip
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = monotonic()
out = Path(mkdtemp(prefix="mc7_ap5_cert_", dir="."))
print("certificate directory", out.resolve(), flush=True)

def audit(n, B):
    red = blue = n7 = n5 = 0
    for a,b,c,d,e,f,g in combinations(range(n),7):
        n7 += 1
        red += not any(p in B for p in ((a,b),(b,c),(c,d),(d,e),(e,f),(f,g),(a,g)))
    for a,b,c,d,e in combinations(range(n),5):
        n5 += 1
        blue += all(p in B for p in ((a,e),(b,e),(b,d),(c,d)))
    return len(B), n7, red, n5, blue

B25 = {p for i in range(6) for p in combinations(range(4*i,4*i+4),2)}
for i,s in enumerate((1,7,11,15,19)):
    B25.update((s,j) for j in range(4*i+4,4*i+7))
B25.update((i,24) for i in (0,2,3,23))
lower = audit(25,B25)
assert lower == (55,480700,0,53130,0)
print("lower witness (blue edges, seven-sets, red MC7, five-sets, blue AP5)", lower, flush=True)

def catalogue():
    ps = list(combinations(range(5),2))
    good = []
    for A in combinations(range(8),4):
        w = "".join("0" if i in A else "1" for i in range(8))
        if any(w[:i].count("0") < w[:i].count("1") for i in range(1,9)): continue
        for c in range(9):
            def blue(i,j):
                a,b = sorted(((i+c)%8,(j+c)%8))
                return w[a] >= w[b]
            if not any(all(blue(x,y) for x,y in ((a,e),(b,e),(b,d),(m,d)))
                       for a,b,m,d,e in combinations(range(8),5)):
                good.append(w[:c]+"X"+w[c:])
    pref = {w[:i] for w in good for i in range(10)}
    change = [[(i,"X" if c==5 else "0" if c==a else "1")
               for i,(a,b) in enumerate(ps) if c in (5,a,b)] for c in range(6)]
    words = []
    def visit(w,st,left):
        if len(w)==21:
            u,v = w.split("X")
            s = v+u
            z = len(v)
            used = 0
            for j in range(20):
                p = sum(1<<i for i in range(j) if
                        (s[i]<=s[j] if i<z<=j else s[i]>=s[j]))
                if used & (p&(p-1)): return
                if p: used |= p ^ (1<<(p.bit_length()-1))
            words.append(w)
            return
        for c in range(6):
            if not left[c]: continue
            ns = st.copy()
            for i,k in change[c]:
                ns[i] += k
                if ns[i] not in pref: break
            else:
                left[c] -= 1
                visit(w+("X" if c==5 else str(c)),ns,left)
                left[c] += 1
    visit("",[""]*10,[4]*5+[1])
    assert len(set(words)) == len(words) == 1485
    return words

words = catalogue()
V = range(26)
pool = IDPool()
new = pool.id
F = []
def clause(*ls): F.append(list(ls))
def OR(xs):
    if len(xs)==1: return xs[0]
    v = new()
    for x in xs: clause(-x,v)
    F.append([-v]+list(xs))
    return v
def AND(x,y):
    v = new()
    F.extend([[-v,x],[-v,y],[v,-x,-y]])
    return v
def total(xs,K):
    if len(xs)==1: return xs
    mid = len(xs)//2
    A,B = total(xs[:mid],K),total(xs[mid:],K)
    C = [new() for _ in range(min(K,len(A)+len(B)))]
    for i in range(len(A)+1):
        for j in range(len(B)+1):
            t = i+j
            if 1<=t<=len(C):
                F.append(([-A[i-1]] if i else [])+([-B[j-1]] if j else [])+[C[t-1]])
            if t<len(C):
                F.append(([A[i]] if i<len(A) else [])+([B[j]] if j<len(B) else [])+[-C[t]])
    for a,b in zip(C,C[1:]): clause(a,-b)
    return C

E = {p:new() for p in combinations(V,2)}
def edge(i,j): return E[min(i,j),max(i,j)]
D = [total([edge(i,j) for j in V if i!=j],25) for i in V]
for i in V: clause(D[i][4])
T = {(b,j):new() for b in V for j in range(b,26)}
for b in V:
    clause(T[b,25])
    for j in range(b,25): clause(-T[b,j],T[b,j+1])
for a,b,j in combinations(V,3):
    clause(-E[a,j],-E[b,j],T[a,j])
    clause(-E[a,j],-E[b,j],-T[b,j-1])

def peel(reverse):
    missing = []
    keep = {}
    for j in range(1,26):
        rows = list(range(j))
        if reverse: rows.reverse()
        p = E[rows[0],j]
        for i in rows[1:]:
            keep[i,j] = AND(p,E[i,j])
            p = OR([p,E[i,j]])
        missing.append(-p)
    cols = {}
    for i in sorted({i for i,j in keep}):
        js = sorted((j for a,j in keep if a==i),reverse=not reverse)
        p = keep[i,js[0]]
        for j in js[1:]:
            cols.setdefault(j,[]).append(AND(p,keep[i,j]))
            p = OR([p,keep[i,j]])
        missing.append(-p)
    assert len(cols)==23
    for xs in cols.values():
        for x,y in combinations(xs,2): clause(-x,-y)
        missing.append(-OR(xs))
    assert len(missing)==72
    return missing
miss1,miss2 = peel(False),peel(True)

P = {(h,i,j):new() for h in (2,3) for i,j in E if j-i>=h}
for i,m,j in combinations(V,3):
    clause(E[i,m],E[m,j],P[2,i,j])
    if m-i>=2: clause(-P[2,i,m],E[m,j],P[3,i,j])
    if j-m>=2: clause(E[i,m],-P[2,m,j],P[3,i,j])
    if min(m-i,j-m)>=3: clause(-P[3,i,m],-P[3,m,j],E[i,j])

def ranks(v):
    order = [(v+h)%26 for h in range(1,26)]
    cut = 25-v
    cs,ge,le = {},{},{}
    for u in order:
        labels = cs[u] = [new() for _ in range(5)]
        roles = [edge(u,v)]+labels
        F.append(roles)
        for x,y in combinations(roles,2): clause(-x,-y)
        ge[u] = [-edge(u,v)]+[OR(labels[r:]) for r in range(1,5)]
        le[u] = [OR(labels[:r+1]) for r in range(4)]+[-edge(u,v)]
    for i,j in combinations(order,2):
        for r in range(5): clause(-ge[i][r],-le[j][r],edge(i,j))
    for r in range(5):
        levels = total([cs[u][r] for u in order],5)
        clause(-levels[4])
        for k in range(1,5):
            clause(levels[k-1],D[v][9-k])
    trie = [{}]
    for w in words:
        if not 0<=cut-w.index("X")<=5: continue
        s = 0
        for c in w:
            if c not in trie[s]:
                trie[s][c] = len(trie)
                trie.append({})
            s = trie[s][c]
    ids,sig,trans = {},{},[]
    for i in range(len(trie)-1,-1,-1):
        key = tuple(sorted((c,ids[k]) for c,k in trie[i].items()))
        if key not in sig:
            sig[key] = len(trans)
            trans.append(dict(key))
        ids[i] = sig[key]
    root,accept = ids[0],sig[()]
    arcs,layer = [],{root}
    for u in order[:cut]+[None]+order[cut:]:
        moves = []
        for s in sorted(layer):
            if u is None:
                if "X" in trans[s]: moves.append((s,None,trans[s]["X"]))
            else:
                moves.append((s,edge(u,v),s))
                for c,d in trans[s].items():
                    if c!="X": moves.append((s,cs[u][int(c)],d))
        arcs.append(moves)
        layer = {d for s,c,d in moves}
    live,rev = {accept},[]
    for moves in reversed(arcs):
        mm = [m for m in moves if m[2] in live]
        rev.append(mm)
        live = {s for s,c,d in mm}
    assert live=={root}
    prev = {root:new()}
    clause(D[v][5],prev[root])
    for mm in reversed(rev):
        dest = sorted({d for _,_,d in mm})
        nxt = {d:new() for d in dest}
        go = {s:[] for s in prev}
        inc = {d:[] for d in dest}
        for s,c,d in mm:
            a = new()
            clause(-a,prev[s]); clause(-a,nxt[d])
            if c is not None: clause(-a,c)
            go[s].append(a); inc[d].append(a)
        for s,L in go.items(): F.append([-prev[s]]+L)
        for d,L in inc.items(): F.append([-nxt[d]]+L)
        prev = nxt
for v in V: ranks(v)
assert (pool.top,len(F)) == (40062,211819)

# Allocate the branch-specific counters in the same order as in turn 6,
# even though the still-open branch is now solved first.
def branch(a):
    slack = 14-a
    X = [[-D[a][5]]]+[[D[i][5]] for i in range(a)]
    extra = []
    for i in V:
        base = 5+(i<a)
        if i!=a: extra += D[i][base:base+slack]
        if i!=a and base+slack<25: X.append([-D[i][base+slack]])
    def budget(xs,k):
        return CardEnc.atmost(xs,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses
    X += budget(extra+miss1+miss2,slack)
    if slack>=2: X += budget(miss1,slack//2)+budget(miss2,slack//2)
    elif slack==1: X += [[-x] for x in miss1+miss2]
    return X,pool.top
branches = {a:branch(a) for a in reversed(range(15))}

def text(clauses):
    return "".join(" ".join(map(str,c))+" 0\n" for c in clauses).encode()
common = text(F)
manifest = []
def check_and_save(a,FF,proof):
    label = f"anchor{a+1:02d}"
    X,top = branches[a]
    cnf = f"p cnf {top} {len(FF)}\n".encode()+common+text(X)
    hc = sha256(cnf).hexdigest()
    with gzip.open(out/(label+".cnf.gz"),"wb",compresslevel=1) as f: f.write(cnf)
    hp = sha256()
    additions = 0
    with Solver(name="m22",bootstrap_with=FF) as ck, gzip.open(
            out/(label+".drup.gz"),"wb",compresslevel=1) as f:
        for line in proof:
            if line.startswith("d "): continue
            c = list(map(int,line.split()))
            assert c.pop()==0
            if ck.propagate(assumptions=[-x for x in c])[0]:
                raise RuntimeError(f"{label}: failed RUP at addition {additions+1}")
            additions += 1
            raw = (line+"\n").encode()
            f.write(raw); hp.update(raw)
            if not c or not ck.add_clause(c,no_return=False):
                if c: f.write(b"0\n"); hp.update(b"0\n")
                break
        else: raise RuntimeError(f"{label}: no checked root contradiction")
    entry = f"{a+1:02d} {additions} {hc} {hp.hexdigest()}"
    manifest.append(entry)
    (out/"manifest.txt").write_text("\n".join(sorted(manifest))+"\n")
    print("CHECKED",entry,"elapsed",round(monotonic()-start,2),flush=True)

for a in [0]+list(reversed(range(1,15))):
    elapsed = monotonic()-start
    if elapsed>248: break
    FF = F+branches[a][0]
    with Solver(name="g4",bootstrap_with=FF,with_proof=True) as sol:
        clock = Timer(min(110 if a==0 else 19,254-elapsed),sol.interrupt)
        clock.start()
        try: ans = sol.solve_limited(expect_interrupt=True)
        finally: clock.cancel(); clock.join()
        print("anchor",a+1,"result",ans,"conflicts",sol.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,2),flush=True)
        if ans is True:
            positive = set(sol.get_model())
            B = {p for p,x in E.items() if x in positive}
            cert = audit(26,B)
            print("26-vertex enumeration",cert,"BLUE HEX ROWS",
                  " ".join(format(sum(1<<(j-i-1) for j in range(i+1,26) if (i,j) in B),"x")
                           for i in V),flush=True)
            assert cert[1:] == (657800,0,65780,0)
            break
        if ans is False: check_and_save(a,FF,sol.get_proof() or [])
        elif a==0: break
print("checked anchors in this directory:",[int(s[:2]) for s in sorted(manifest)],flush=True)
if len(manifest)==15:
    print("COMPLETE manifest SHA-256",sha256((out/"manifest.txt").read_bytes()).hexdigest(),
          "total checked RUP additions",sum(int(s.split()[1]) for s in manifest),flush=True)
```
