```python
from itertools import combinations, product
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

start = monotonic()
deadline = start + 284
n = 26
V = range(n)
pairs = list(combinations(V, 2))

words = [set() for _ in range(21)]
buf = bytearray(20)
for head in product(range(5), repeat=5):
    if any(x < y for x,y in zip(head,head[1:])):
        continue
    p = sum(head)
    cut = 20-p
    def walk(i,c,m,cross,bad):
        if i == cut and cross is None:
            walk(i,(0,)*5,(0,)*5,tuple(sum(m[:r+1]) for r in range(5)),bad)
            return
        if i == 20:
            words[p].add(bytes(buf[cut:]+buf[:cut]))
            return
        for r in range(5):
            if c[r] >= (4 if cross is None else head[r]) or (r and c[r]==c[r-1]):
                continue
            col = sum(m[r:]) | (cross[r] if cross is not None else 0)
            if bad & (col & (col-1)):
                continue
            cc,mm = list(c),list(m)
            cc[r] += 1
            mm[r] |= 1 << i
            buf[i] = r
            walk(i+1,tuple(cc),tuple(mm),cross,
                 bad | (col ^ (1 << (col.bit_length()-1)) if col else 0))
    walk(0,head,(0,)*5,None,0)

allwords = set.union(*words)
def free_prefix(w):
    c = [0]*5
    for i,r in enumerate(w):
        c[r] += 1
        if c[r] == 4:
            return i

front = max(map(free_prefix,allwords))
back = max(free_prefix(w[::-1]) for w in allwords)
radius = 5+max(front,back)
assert (sum(map(len,words)),len(allwords),front,back,radius)==(1485,378,5,6,11)

F = []
nv = 0
def new():
    global nv
    nv += 1
    return nv
no = new()
F.append([-no])

def OR(xs):
    if not xs: return no
    if len(xs)==1: return xs[0]
    z = new()
    F.extend([[-x,z] for x in xs])
    F.append([-z,*xs])
    return z

def total(xs,k):
    if len(xs)<2: return list(xs)
    mid = len(xs)//2
    a,b = total(xs[:mid],k),total(xs[mid:],k)
    o = [new() for _ in range(min(k,len(xs)))]
    for i in range(len(a)+1):
        for j in range(min(len(b),len(o)-i)+1):
            t = i+j
            if t:
                F.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[o[t-1]])
            if t<len(o):
                F.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-o[t]])
    return o

def exact(o,k):
    return ([o[k-1]] if k else [])+([-o[k]] if k<len(o) else [])

X,R,G = {},{},{}
for u,v in pairs:
    x = X[u,v] = X[v,u] = new()
    g = [new() for _ in range(5)]
    F.append([x,*g])
    F.extend([[-a,-b] for a,b in combinations([x,*g],2)])
    for i,j,gs in ((u,v,g),(v,u,g[::-1])):
        R[i,j] = gs
        G[i,j] = [-x]+[OR(gs[k:]) for k in range(1,5)]

for a,b,c in combinations(V,3):
    for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
        for t in range(5):
            F.append([X[k,i],-G[i,j][t],-G[j,k][4-t]])

for a,b,c,d,e in combinations(V,5):
    F.append([-X[a,e],-X[b,e],-X[b,d],-X[c,d]])
P = {}
for i in V:
    for j in range(i+1,n):
        P[i,j,1] = -X[i,j]
        for h in range(2,min(5,j-i)+1):
            z = P[i,j,h] = new()
            for u in range(i+h-1,j):
                F.append([-P[i,u,h-1],X[u,j],z])
        for u in range(i+5,j):
            F.append([-P[i,u,5],X[u,j],X[i,j]])
for s in combinations(V,7):
    if all((s[i]-s[i-1])%n>=3 for i in range(7)):
        F.append([X[s[i-1],s[i]] for i in range(7)])

D = []
for v in V:
    cw = [(v+j)%n for j in range(1,n)]
    d = total([X[v,u] for u in cw],20)
    D.append(d)
    F.extend([[d[4]],[-d[19]]])
    for r in range(5):
        z = total([R[v,u][r] for u in cw],5)
        F.extend([[-z[4]],[d[5],z[3]]])

for v in V:
    for w in V:
        if w==v: continue
        d = (w-v)%n
        t = min(d,n-d)
        x = X[v,w]
        if t>radius:
            F.append([D[v][5],-x])
            continue
        step = 1 if d==t else -1
        arc = [(v+step*j)%n for j in range(1,t)]
        for u in arc:
            F.append([D[v][5],-x,X[v,u],X[u,w]])
        for r in range(5):
            if len(arc)>=4:
                o = total([R[v,u][r] for u in arc],4)
                F.append([D[v][5],-x,-o[3]])

trie = {}
for p,ws in enumerate(words):
    for word in sorted(ws):
        t = trie
        for r in (*word[:p],5,*word[p:]):
            t = t.setdefault(r,{})
intern,table = {},[]
def merge(t):
    k = tuple((a,merge(q)) for a,q in sorted(t.items()))
    if k not in intern:
        intern[k] = len(table)
        table.append(dict(k))
    return intern[k]
root = merge(trie)

for v in V:
    cut = 25-v
    layers = [{} for _ in range(25)]
    outs = [[] for _ in range(25)]
    @lru_cache(None)
    def diagram(i,q,ones,fives):
        if i==cut:
            q = table[q].get(5,-1)
            if q<0: return -1
        if i==25: return 0 if q==0 else -1
        possible = [(r,u) for r,u in table[q].items() if r!=5]
        if (i+1<=radius and ones<4) or (25-i<=radius and fives>0):
            possible.append((6,q))
        nxt = []
        for r,u in possible:
            dest = diagram(i+1,u,ones+(r==0),fives+(r==4))
            if dest>=0: nxt.append((r,dest))
        if not nxt: return -1
        key = tuple(nxt)
        if key not in layers[i]:
            layers[i][key] = len(outs[i])
            outs[i].append(key)
        return layers[i][key]
    assert diagram(0,root,0,0)==0
    tight = -D[v][5]
    now = [tight]
    for i in range(25):
        u = (v+1+i)%n
        lab = [*R[v,u],no,X[v,u]]
        nxt = [new() for _ in outs[i+1]] if i<24 else [tight]
        incoming = [[] for _ in nxt]
        support = [[] for _ in lab]
        for z,edges in zip(now,outs[i]):
            arcs = []
            for r,k in edges:
                a = new()
                F.extend([[-a,z],[-a,lab[r]],[-a,nxt[k]]])
                arcs.append(a)
                incoming[k].append(a)
                support[r].append(a)
            F.append([-z,*arcs])
        for z,arcs in zip(nxt,incoming): F.append([-z,*arcs])
        for r in (0,1,2,3,4,6): F.append([-tight,-lab[r],*support[r]])
        now = nxt
    diagram.cache_clear()

first,last,mid = {},{},{}
slots = []
for j in range(1,n):
    col = [X[i,j] for i in range(j)]
    slots.extend(total(col,2))
    for i,x in enumerate(col):
        lo,hi = OR(col[:i]),OR(col[i+1:])
        first[i,j] = -OR([-x,lo])
        last[i,j] = -OR([-x,hi])
        mid[i,j] = -OR([-x,-lo,-hi])
for a,b,c,d in combinations(V,4):
    q = [-X[a,b],-X[a,c],-X[a,d],-X[b,c],-X[b,d],-X[c,d]]
    F.extend([q+[first[a,d]],q+[last[b,c]]])
for i in range(1,24):
    z = total([mid[i,j] for j in range(i+2,n)],2)
    slots.append(z[0])
    if len(z)>1: F.append([-z[1]])
assert len(slots)==72
missing = total([-x for x in slots],8)
excess = total([q for d in D for q in d[5:19]],15)
high = total([d[5] for d in D],15)

def dimacs_line(q):
    return (" ".join(map(str,q))+" 0\n").encode("ascii")
base_hash = sha256()
for q in F: base_hash.update(dimacs_line(q))
print("canonical base (headerless DIMACS):",nv,len(F),base_hash.hexdigest(),flush=True)
assert (nv,len(F))==(65955,418566)

hint25 = {(i,j) for i,j in pairs if j<25 and j-i<=3}
hint25.update((i-1,j-1) for i,j in [(1,5),(1,24),(2,24),(2,25)])
hint25.difference_update((i-1,j-1) for i,j in [(2,4),(2,5),(21,24),(22,24)])
hint = [X[i,j] if (i,j) in hint25 or (j==25 and j-i<=3) else -X[i,j] for i,j in pairs]

def recount(n,blue):
    mc=ap=n7=n5=0
    for s in combinations(range(n),7):
        n7+=1
        mc+=((s[0],s[-1]) not in blue and all(x not in blue for x in zip(s,s[1:])))
    for a,b,c,d,e in combinations(range(n),5):
        n5+=1
        ap+=all(x in blue for x in ((a,e),(b,e),(b,d),(c,d)))
    return len(blue),mc,n7,ap,n5
print("lower witness (m,red copies,7-subsets,blue copies,5-subsets):",
      recount(25,hint25),flush=True)

# Finish the pending 71-edge proof first. Recheck earlier branches on
# this identical base only if time remains. Never accept a timeout.
for m in (71,65,66,67,68):
    remaining = deadline-monotonic()
    if remaining < 8: break
    e = 2*m-130
    units = exact(missing,72-m)+exact(excess,e)+[-high[e]]+[-d[5+e] for d in D]
    digest = base_hash.copy()
    for x in units: digest.update(dimacs_line([x]))
    print("branch",m,"CNF SHA256 (same serialization):",digest.hexdigest(),flush=True)
    with Solver(name="g4",bootstrap_with=F,with_proof=True) as S:
        for x in units: S.add_clause([x])
        S.set_phases(hint)
        timer = Timer(min(110 if m==71 else 45,remaining-3),S.interrupt)
        timer.start()
        try:
            ans = S.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("m",m,"status",ans,"conflicts",S.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,2),flush=True)
        if ans is True:
            pos = set(S.get_model())
            blue = {(i,j) for i,j in pairs if X[i,j] in pos}
            cert = recount(26,blue)
            assert cert==(m,0,657800,0,65780)
            print("BLUE 1-based:",sorted((i+1,j+1) for i,j in blue),cert,flush=True)
            break
        if ans is None: continue
        proof = S.get_proof()
    ph = sha256()
    for line in proof: ph.update((line+"\n").encode("ascii"))
    print("m",m,"proof SHA256",ph.hexdigest(),flush=True)
    checked = 0
    closed = False
    with Solver(name="m22",bootstrap_with=F) as C:
        for x in units: C.add_clause([x])
        for line in proof+["0"]:
            if line.startswith("d"): continue
            q = list(map(int,line.split()))
            assert q.pop()==0
            ok,_ = C.propagate(assumptions=[-x for x in q])
            assert not ok, ("non-RUP addition",m,checked+1,q)
            checked+=1
            if not q:
                closed=True
                break
            C.add_clause(q)
            if checked%1000==0 and monotonic()>deadline: break
    print("m",m,"independent RUP",("CHECKED TO EMPTY" if closed else "INCOMPLETE"),
          "additions",checked,"elapsed",round(monotonic()-start,2),flush=True)
    del proof
```
