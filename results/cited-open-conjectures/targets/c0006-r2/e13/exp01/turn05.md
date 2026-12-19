```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import gzip, shutil, subprocess
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# At first anchor 15 the degree sum is already 14*6+12*5=144.
# Consequently all 12 vertices 15,...,26 are saturated simultaneously.
# Compile their possible rank words into small deterministic automata.
n = 26
V = range(n)
work = Path(mkdtemp(prefix="mc7_threshold_proofs_", dir="."))
t0 = monotonic()

def rank_words():
    pairs = list(combinations(range(5), 2))
    good = []
    for A in combinations(range(8), 4):
        w = "".join("0" if i in A else "1" for i in range(8))
        if any(w[:i].count("0") < w[:i].count("1") for i in range(9)):
            continue
        for c in range(9):
            def blue(i,j):
                a,b = sorted(((i+c)%8,(j+c)%8))
                return w[a] >= w[b]
            if not any(blue(a,e) and blue(b,e) and blue(b,d) and blue(m,d)
                       for a,b,m,d,e in combinations(range(8),5)):
                good.append(w[:c]+"X"+w[c:])
    pref = {s[:k] for s in good for k in range(10)}
    change = {c:[(i,"X" if c==5 else "0" if c==a else "1")
                 for i,(a,b) in enumerate(pairs) if c in (5,a,b)] for c in range(6)}
    words = []
    def visit(w, state, left):
        if not any(left):
            s1,s2 = w.split("X")
            s = s2+s1
            q = len(s2)
            used = 0
            for j in range(20):
                p = sum(1<<i for i in range(j)
                        if (s[i]<=s[j] if i<q<=j else s[i]>=s[j]))
                if used & (p&(p-1)):
                    return
                if p: used |= p ^ (1<<(p.bit_length()-1))
            words.append(w)
            return
        for c in range(6):
            if not left[c]: continue
            st = state[:]
            for i,k in change[c]:
                st[i] += k
                if st[i] not in pref: break
            else:
                left[c] -= 1
                visit(w+("X" if c==5 else str(c)),st,left)
                left[c] += 1
    visit("",[""]*10,[4]*5+[1])
    return words

words = rank_words()
assert len(words)==1485
print("core-word catalogue",len(words),"elapsed",round(monotonic()-t0,2),flush=True)

pool = IDPool()
F = []
E = {p:pool.id(("blue",p)) for p in combinations(V,2)}
def edge(i,j):
    return E[min(i,j),max(i,j)]
def card(xs,lo,hi):
    if lo:
        F.extend(CardEnc.atleast(xs,bound=lo,vpool=pool,encoding=EncType.seqcounter).clauses)
    if hi<len(xs):
        F.extend(CardEnc.atmost(xs,bound=hi,vpool=pool,encoding=EncType.seqcounter).clauses)

for i in V:
    degree = 6 if i<14 else 5
    card([edge(i,j) for j in V if j!=i],degree,degree)

T = {(b,j):pool.id() for b in V for j in range(b,n)}
for b in V:
    F.append([T[b,25]])
    for j in range(b,25): F.append([-T[b,j],T[b,j+1]])
for a,b,j in combinations(V,3):
    F.append([-E[a,j],-E[b,j],T[a,j]])
    F.append([-E[a,j],-E[b,j],-T[b,j-1]])

# Equality in the three peelings. First remove the first predecessor at
# each column (<=25). Then remove the latest surviving successor at
# each row (<=24). The rest has at most one edge in each column 2..24
# (zero-based): two such edges give an AP5 by undoing both peelings.
# With 72 edges, all these capacities must be used.
nonfirst = {}
for j in range(1,n):
    F.append([E[i,j] for i in range(j)])
    pref = E[0,j]
    for i in range(1,j):
        x = nonfirst[i,j] = pool.id()
        F.extend([[-x,pref],[-x,E[i,j]],[-pref,-E[i,j],x]])
        y = pool.id()
        F.extend([[-pref,y],[-E[i,j],y],[pref,E[i,j],-y]])
        pref = y
third = {j:[] for j in range(2,25)}
for i in range(1,25):
    F.append([nonfirst[i,j] for j in range(i+1,26)])
    suff = nonfirst[i,25]
    for j in range(24,i,-1):
        x = pool.id()
        third[j].append(x)
        y = nonfirst[i,j]
        F.extend([[-x,suff],[-x,y],[-suff,-y,x]])
        v = pool.id()
        F.extend([[-suff,v],[-y,v],[suff,y,-v]])
        suff=v
for xs in third.values():
    F.append(xs)
    for x,y in combinations(xs,2): F.append([-x,-y])

P = {(d,i,j):pool.id() for d in (2,3) for i,j in E if j-i>=d}
for i,m,j in combinations(V,3):
    F.append([E[i,m],E[m,j],P[2,i,j]])
    if m-i>=2: F.append([-P[2,i,m],E[m,j],P[3,i,j]])
    if j-m>=2: F.append([E[i,m],-P[2,m,j],P[3,i,j]])
    if min(m-i,j-m)>=3: F.append([-P[3,i,m],-P[3,m,j],E[i,j]])

def saturate(v):
    order = [(v+i)%n for i in range(1,n)]
    cut = n-1-v
    valid = [w for w in words if 0<=cut-w.index("X")<=5]
    # Reduced acyclic deterministic automaton on core letters plus seam.
    trie = [{}]
    for w in valid:
        s=0
        for c in w:
            if c not in trie[s]:
                trie[s][c]=len(trie)
                trie.append({})
            s=trie[s][c]
    ids = {}; sig = {}; trans=[]
    for i in range(len(trie)-1,-1,-1):
        key=tuple(sorted((c,ids[k]) for c,k in trie[i].items()))
        if key not in sig:
            sig[key]=len(trans);trans.append(dict(key))
        ids[i]=sig[key]
    start,accept=ids[0],sig[()]
    tokens = order[:cut]+[None]+order[cut:]
    letters = {}
    for u in order:
        cs=letters[u]=[pool.id() for _ in range(5)]
        roles=[edge(u,v)]+cs
        F.append(roles)
        for x,y in combinations(roles,2): F.append([-x,-y])
    # Compute only states that lie on a source-to-sink path in this layer.
    arcs=[];layers=[{start}]
    for u in tokens:
        nxt=set();moves=[]
        for s in sorted(layers[-1]):
            if u is None:
                if "X" in trans[s]: moves.append((s,None,trans[s]["X"]))
            else:
                moves.append((s,edge(u,v),s))
                for c,d in trans[s].items():
                    if c!="X": moves.append((s,letters[u][int(c)],d))
        nxt.update(d for s,c,d in moves)
        layers.append(nxt);arcs.append(moves)
    live={accept}; rev=[]
    for moves in reversed(arcs):
        mm=[m for m in moves if m[2] in live]
        rev.append(mm)
        live={s for s,c,d in mm}
    assert live=={start}
    prev={start:pool.id()};F.append([prev[start]])
    for moves in reversed(rev):
        dest=sorted({d for _,_,d in moves})
        nxt={d:pool.id() for d in dest}
        out={s:[] for s in prev};inc={d:[] for d in dest}
        for s,c,d in moves:
            a=pool.id()
            F.extend([[-a,prev[s]],[-a,nxt[d]]])
            if c is not None: F.append([-a,c])
            out[s].append(a);inc[d].append(a)
        for s in prev: F.append([-prev[s]]+out[s])
        for d in dest: F.append([-nxt[d]]+inc[d])
        prev=nxt
    F.append([prev[accept]])
    for i,j in combinations(order,2):
        for r in range(5):
            for s in range(r+1):
                F.append([-letters[i][r],-letters[j][s],edge(i,j)])
    return len(valid),len(trans),sum(map(len,rev))

for v in [14,25,24,15,23,16,22,17,21,18,20,19]:
    stats=saturate(v)
    print("saturated",v+1,"words/states/arcs",stats,flush=True)
print("branch 15 CNF",pool.top,len(F),"build seconds",round(monotonic()-t0,2),flush=True)

def verify_model(model):
    m=set(k for k in model if k>0)
    B={p for p,x in E.items() if x in m}
    red=blue=n7=n5=0
    for a,b,c,d,e,f,g in combinations(V,7):
        n7+=1
        red+=not any(x in B for x in ((a,b),(b,c),(c,d),(d,e),(e,f),(f,g),(a,g)))
    for a,b,c,d,e in combinations(V,5):
        n5+=1
        blue+=all(x in B for x in ((a,e),(b,e),(b,d),(c,d)))
    print("enumeration",red,blue,n7,n5,"blue rows",
          " ".join(format(sum(1<<(j-i-1) for j in range(i+1,n) if (i,j) in B),"x") for i in V))
    assert (red,blue,n7,n5)==(0,0,657800,65780)

def verify_proof(proof):
    digest=sha256()
    with gzip.open(work/"branch15.drat.gz","wt") as out:
        for line in proof:
            out.write(line+"\n");digest.update((line+"\n").encode())
    with gzip.open(work/"branch15.cnf.gz","wt") as out:
        out.write(f"p cnf {pool.top} {len(F)}\n")
        for c in F: out.write(" ".join(map(str,c))+" 0\n")
    with Solver(name="m22") as ck:
        for c in F:
            if not ck.add_clause(c,no_return=False):
                print("checked: input propagation contradiction",flush=True);return
        count=0
        for line in proof:
            if line.startswith("d "): continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            if ck.propagate(assumptions=[-x for x in c])[0]:
                print("UNCHECKED non-RUP addition",count+1,flush=True);return
            count+=1
            if not c or not ck.add_clause(c,no_return=False):
                print("CHECKED branch 15 RUP",count,"sha256",digest.hexdigest(),work,flush=True)
                return
    print("UNCHECKED: no final contradiction",flush=True)

with Solver(name="g4",bootstrap_with=F,with_proof=True) as sol:
    for budget in (10000,30000,80000,150000,240000):
        if monotonic()-t0>190: break
        sol.conf_budget(budget)
        ans=sol.solve_limited()
        print("branch 15",ans,"conflicts",sol.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-t0,2),flush=True)
        if ans is True:
            verify_model(sol.get_model());break
        if ans is False:
            verify_proof(sol.get_proof() or []);break
```
