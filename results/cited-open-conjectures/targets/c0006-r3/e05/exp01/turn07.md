```python
from itertools import combinations, product
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

start = monotonic()
deadline = start + 282
n = 26
V = range(n)
pairs = list(combinations(V, 2))
F = []
nv = 0

def new():
    global nv
    nv += 1
    return nv

no = new()
F.append([-no])
yes = -no

def OR(xs):
    xs = [x for x in xs if x != no]
    if not xs: return no
    if yes in xs: return yes
    if len(xs) == 1: return xs[0]
    z = new()
    F.extend([[-x,z] for x in xs])
    F.append([-z,*xs])
    return z

def AND(*xs):
    return -OR([-x for x in xs])

def total(xs,k):
    if len(xs) < 2: return list(xs)
    mid = len(xs)//2
    a,b = total(xs[:mid],k),total(xs[mid:],k)
    o = [new() for _ in range(min(k,len(xs)))]
    for i in range(len(a)+1):
        for j in range(min(len(b),len(o)-i)+1):
            t = i+j
            if t:
                F.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[o[t-1]])
            if t < len(o):
                F.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-o[t]])
    return o

def exact(o,k):
    return ([o[k-1]] if k else [])+([-o[k]] if k<len(o) else [])

X = {}
for a,b in pairs:
    X[a,b] = X[b,a] = new()

for a,b,c,d,e in combinations(V,5):
    F.append([-X[a,e],-X[b,e],-X[b,d],-X[c,d]])

# L_h(u,v) is EXACT reachability by h clockwise red edges, on the arc
# from u to v, without passing v. p(u,v) is the initial run of true
# L_1,L_2,... . Unlike symmetrized ranks, these ranks are additive:
# if uw,uv,vw are red in clockwise order, then
# p(u,w) >= p(u,v)+p(v,w). Concatenation supplies all lengths from 2
# to that sum, and uw supplies length 1.
L,P,R = {},{},{}
for d in range(1,n):
    for u in V:
        v = (u+d)%n
        l = [yes,-X[u,v]]
        for h in range(2,6):
            l.append(OR([AND(L[u,(u+t)%n][h-1], -X[(u+t)%n,v])
                         for t in range(h-1,d)]))
        L[u,v] = l
        p = [yes,l[1]]
        for h in range(2,6):
            p.append(AND(p[-1],l[h]))
        P[u,v] = p
        R[u,v] = [AND(p[h],-p[h+1]) for h in range(1,5)]+[p[5]]

for u,v in pairs:
    for a,b in ((u,v),(v,u)):
        # Exact MC7 obstruction: any cycle splits into paths of lengths
        # 3 and 4. Splits 2+5 give additional valid propagation.
        for h in (2,3,4,5):
            F.append([-L[a,b][h],-L[b,a][7-h]])
        for h in range(2,6):
            F.append([-P[a,b][h],-P[b,a][7-h]])

for a,b,c in combinations(V,3):
    for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
        A,B,C = P[u,v],P[v,w],P[u,w]
        for i in range(1,6):
            for j in range(1, min(5,6-i)+1):
                if A[i]==no or B[j]==no: continue
                # A red arc cannot have all lengths 1..6 (its reverse
                # is a red edge). A sum >=6 already contradicts red uw.
                z = C[i+j] if i+j<=5 else no
                F.append([X[u,w],-A[i],-B[j],z])
        for h in range(2,6):
            for i in range(1,h):
                s,t = L[u,v][i],L[v,w][h-i]
                if s!=no and t!=no:
                    F.append([-s,-t,L[u,w][h]])

for s in combinations(V,7):
    if all((s[i]-s[i-1])%n>=3 for i in range(7)):
        F.append([X[s[i-1],s[i]] for i in range(7)])

D = []
for v in V:
    cw = [(v+j)%n for j in range(1,n)]
    d = total([X[v,u] for u in cw],20)
    D.append(d)
    F.extend([[d[4]],[-d[19]]])
    # Both outgoing p and incoming p give five clique classes (the latter
    # read anticlockwise). At a tight root each multiset is 1^4,...,5^4.
    # Since p(v,u)+p(u,v)<=6 on red edges, summing at a tight root forces
    # equality on EVERY incident red edge.
    for r in range(5):
        for opts in ([R[v,u][r] for u in cw],[R[u,v][r] for u in cw]):
            z = total(opts,5)
            F.extend([[-z[4]],[d[5],z[3]]])
        for u in cw:
            F.append([d[5],-R[v,u][r],R[u,v][4-r]])
            F.append([d[5],-R[u,v][4-r],R[v,u][r]])

# Independent local cross-check of the additive ranks on the known
# avoiding 25-colouring, including both directions at its tight roots.
hint25 = {(i,j) for i,j in pairs if j<25 and j-i<=3}
hint25.update((i-1,j-1) for i,j in [(1,5),(1,24),(2,24),(2,25)])
hint25.difference_update((i-1,j-1) for i,j in [(2,4),(2,5),(21,24),(22,24)])
def check_ranks_25():
    bb = hint25 | {(j,i) for i,j in hint25}
    paths,rank = {},{}
    for d in range(1,25):
        for u in range(25):
            v = (u+d)%25
            lengths = {1} if (u,v) not in bb else set()
            for t in range(1,d):
                w = (u+t)%25
                if (w,v) not in bb:
                    lengths.update(x+1 for x in paths[u,w])
            paths[u,v] = lengths
            rank[u,v] = next(i for i in range(26) if i+1 not in lengths)
    for u in range(25):
        nb = [v for v in range(25) if v!=u and (u,v) not in bb]
        for v in nb:
            assert rank[u,v]+rank[v,u]<=6
            if len(nb)==20: assert rank[u,v]+rank[v,u]==6
        for f in (lambda w:rank[u,w], lambda w:rank[w,u]):
            assert all(sum(f(w)==r for w in nb)<=4 for r in range(1,6))
    for a,b,c in combinations(range(25),3):
        if not any((i,j) in bb for i,j in ((a,b),(b,c),(a,c))):
            for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
                assert rank[i,k]>=rank[i,j]+rank[j,k]
    print("25-witness: additive ranks and tight complement checked;"
          " tight roots",sum(sum((v,w) in bb for w in range(25))==4
                                for v in range(25)), flush=True)
check_ranks_25()

# All permitted cut-marked rank words at a tight root.
words = [set() for _ in range(21)]
w = bytearray(20)
for h in product(range(5),repeat=5):
    if any(x<y for x,y in zip(h,h[1:])): continue
    p = sum(h)
    split = 20-p
    def visit(i,c,m,cr,bad):
        if i==split and cr is None:
            visit(i,(0,)*5,(0,)*5,tuple(sum(m[:r+1]) for r in range(5)),bad)
            return
        if i==20:
            words[p].add(bytes(w[split:]+w[:split]))
            return
        for r in range(5):
            if c[r]>=(4 if cr is None else h[r]) or (r and c[r]==c[r-1]):
                continue
            col = sum(m[r:]) | (cr[r] if cr is not None else 0)
            if bad & (col & (col-1)): continue
            cc,mm = list(c),list(m)
            cc[r]+=1
            mm[r]|=1<<i
            w[i]=r
            visit(i+1,tuple(cc),tuple(mm),cr,
                  bad | (col ^ (1<<(col.bit_length()-1)) if col else 0))
    visit(0,h,(0,)*5,None,0)
assert sum(map(len,words))==1485
trie = {}
for p,ws in enumerate(words):
    for w in sorted(ws):
        t = trie
        for r in (*w[:p],5,*w[p:]): t=t.setdefault(r,{})
intern,table = {},[]
def merge(t):
    k = tuple((a,merge(q)) for a,q in sorted(t.items()))
    if k not in intern:
        intern[k]=len(table)
        table.append(dict(k))
    return intern[k]
root = merge(trie)
for v in V:
    cut = 25-v
    layers = [{} for _ in range(25)]
    outs = [[] for _ in range(25)]
    @lru_cache(None)
    def diagram(i,q):
        if i==cut:
            q=table[q].get(5,-1)
            if q<0: return -1
        if i==25: return 0 if q==0 else -1
        nxt=[]
        for r,u in [*table[q].items(),(6,q)]:
            if r==5: continue
            dest=diagram(i+1,u)
            if dest>=0: nxt.append((r,dest))
        if not nxt: return -1
        key=tuple(nxt)
        if key not in layers[i]:
            layers[i][key]=len(outs[i])
            outs[i].append(key)
        return layers[i][key]
    assert diagram(0,root)==0
    tight=-D[v][5]
    now=[tight]
    for i in range(25):
        u=(v+1+i)%n
        lab=[*R[v,u],no,X[v,u]]
        nxt=[new() for _ in outs[i+1]] if i<24 else [tight]
        incoming=[[] for _ in nxt]
        support=[[] for _ in lab]
        for z,edges in zip(now,outs[i]):
            arcs=[]
            for r,k in edges:
                if lab[r]==no: continue
                a=new()
                F.extend([[-a,z],[-a,lab[r]],[-a,nxt[k]]])
                arcs.append(a)
                incoming[k].append(a)
                support[r].append(a)
            F.append([-z,*arcs])
        for z,arcs in zip(nxt,incoming): F.append([-z,*arcs])
        for r in (0,1,2,3,4,6): F.append([-tight,-lab[r],*support[r]])
        now=nxt
    diagram.cache_clear()

# Three exact edge-total decompositions. Besides first/last/middle,
# peel first-in-column then rightmost-in-row, or last-in-column then
# leftmost-in-row. Remaining entries are unique per column: a second
# survivor extends backwards through the peeled entries to an AP5.
vacancies=[]
first,last,mid={},{},{}
slots=[]
for j in range(1,n):
    col=[X[i,j] for i in range(j)]
    slots.extend(total(col,2))
    for i,x in enumerate(col):
        lo,hi=OR(col[:i]),OR(col[i+1:])
        first[i,j]=AND(x,-lo)
        last[i,j]=AND(x,-hi)
        mid[i,j]=AND(x,lo,hi)
for i in range(1,24):
    row=[mid[i,j] for j in range(i+2,n)]
    z=total(row,2)
    slots.append(z[0])
    if len(z)>1: F.append([-z[1]])
assert len(slots)==72
vacancies.append(total([-x for x in slots],8))
for outer in (True,False):
    peeled=first if outer else last
    slot=[OR([X[i,j] for i in range(j)]) for j in range(1,n)]
    residual=[[] for _ in V]
    for i in V:
        js=list(range(i+1,n))
        if outer: js.reverse()
        prev=no
        for j in js:
            x=AND(X[i,j],-peeled[i,j])
            residual[j].append(AND(x,prev))
            prev=OR([prev,x])
        if (outer and 1<=i<=24) or (not outer and i<=23):
            slot.append(prev)
    for j in (range(2,25) if outer else range(3,26)):
        z=total(residual[j],2)
        slot.append(z[0])
        F.append([-z[1]])
    assert len(slot)==72
    vacancies.append(total([-x for x in slot],8))

excess=total([q for d in D for q in d[5:19]],15)
high=total([d[5] for d in D],15)
hint=[X[i,j] if (i,j) in hint25 or (j==25 and j-i<=3) else -X[i,j]
      for i,j in pairs]

def recount(model,m):
    pos=set(model)
    blue={(i,j) for i,j in pairs if X[i,j] in pos}
    mc=ap=n7=n5=0
    for s in combinations(V,7):
        n7+=1
        mc+=((s[0],s[-1]) not in blue and all(x not in blue for x in zip(s,s[1:])))
    for a,b,c,d,e in combinations(V,5):
        n5+=1
        ap+=all(x in blue for x in ((a,e),(b,e),(b,d),(c,d)))
    assert (len(blue),mc,n7,ap,n5)==(m,0,657800,0,65780)
    print("BLUE 1-based:",sorted((i+1,j+1) for i,j in blue),
          "certificate:",(m,mc,n7,ap,n5),flush=True)

def check(units,proof,stop):
    added=0
    with Solver(name="m22",bootstrap_with=F) as S:
        for x in units: S.add_clause([x])
        for line in proof+["0"]:
            if line.startswith("d"): continue
            q=list(map(int,line.split()))
            assert q.pop()==0
            ok,_=S.propagate(assumptions=[-x for x in q])
            if ok: return "failed RUP",added+1
            added+=1
            if not q: return "checked to empty",added
            S.add_clause(q)
            if added%1000==0 and monotonic()>stop: return "incomplete RUP",added

print("base vars/clauses",nv,len(F),"setup seconds",round(monotonic()-start,2),flush=True)
for m,budget in [(72,43),(69,49),(71,43),(70,48)]:
    if deadline-monotonic()<6: break
    e=2*m-130
    units=exact(excess,e)+[-high[e]]+[-d[5+e] for d in D]
    for vac in vacancies: units+=exact(vac,72-m)
    with Solver(name="g4",bootstrap_with=F,with_proof=True) as S:
        for x in units: S.add_clause([x])
        S.set_phases(hint)
        timer=Timer(max(1,min(budget,deadline-monotonic()-3)),S.interrupt)
        timer.start()
        try:
            ans=S.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("m",m,"status",ans,"conflicts",S.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,2),flush=True)
        if ans is True:
            recount(S.get_model(),m)
            break
        proof=S.get_proof() if ans is False else None
    if proof is not None:
        digest=sha256(("\n".join(proof)+"\n").encode()).hexdigest()
        result=check(units,proof,min(deadline,monotonic()+120))
        print("m",m,"proof",digest,result,flush=True)
        del proof
```
