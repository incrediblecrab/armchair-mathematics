```python
from itertools import combinations, product
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

start = monotonic()
end = start + 282
V = range(26)
pairs = list(combinations(V, 2))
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
            t=i+j
            if t:
                F.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[o[t-1]])
            if t<len(o):
                F.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-o[t]])
    return o

def exact(o,k):
    return ([o[k-1]] if k else [])+([-o[k]] if k<len(o) else [])

def amo(xs):
    if len(xs)>1:
        F.append([-total(xs,2)[1]])

X,R,G = {},{},{}
for a,b in pairs:
    x=X[a,b]=X[b,a]=new()
    g=[new() for _ in range(5)]
    F.append([x,*g])
    F.extend([[-i,-j] for i,j in combinations([x,*g],2)])
    for i,j,gs in ((a,b,g),(b,a,g[::-1])):
        R[i,j]=gs
        G[i,j]=[-x]+[OR(gs[k:]) for k in range(1,5)]

for a,b,c in combinations(V,3):
    for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
        for t in range(5):
            F.append([X[k,i],-G[i,j][t],-G[j,k][4-t]])

for a,b,c,d,e in combinations(V,5):
    F.append([-X[a,e],-X[b,e],-X[b,d],-X[c,d]])

P={}
for i in V:
    for j in range(i+1,26):
        P[i,j,1]=-X[i,j]
        for h in range(2,min(5,j-i)+1):
            z=P[i,j,h]=new()
            for u in range(i+h-1,j):
                F.append([-P[i,u,h-1],X[u,j],z])
        for u in range(i+5,j):
            F.append([-P[i,u,5],X[u,j],X[i,j]])
for s in combinations(V,7):
    if all((s[i]-s[i-1])%26>=3 for i in range(7)):
        F.append([X[s[i-1],s[i]] for i in range(7)])

D,sz=[],[]
for v in V:
    cw=[(v+j)%26 for j in range(1,26)]
    d=total([X[v,u] for u in cw],20)
    D.append(d)
    F.extend([[d[4]],[-d[19]]])
    vs=[]
    for r in range(5):
        z=total([R[v,u][r] for u in cw],5)
        F.extend([[-z[4]],[d[5],z[3]]])
        vs.append(z)
    sz.append(vs)

# Recreate the cut-aware tight-root language, with blue blanks allowed.
words=[set() for _ in range(21)]
w=bytearray(20)
for h in product(range(5),repeat=5):
    if any(x<y for x,y in zip(h,h[1:])): continue
    p=sum(h)
    split=20-p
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
            col=sum(m[r:]) | (cr[r] if cr is not None else 0)
            if bad & (col & (col-1)): continue
            cc,mm=list(c),list(m)
            cc[r]+=1
            mm[r]|=1<<i
            w[i]=r
            visit(i+1,tuple(cc),tuple(mm),cr,
                  bad | (col ^ (1<<(col.bit_length()-1)) if col else 0))
    visit(0,h,(0,)*5,None,0)
assert sum(map(len,words))==1485
trie={}
for p,ws in enumerate(words):
    for w in sorted(ws):
        t=trie
        for r in (*w[:p],5,*w[p:]):
            t=t.setdefault(r,{})
intern={}
table=[]
def merge(t):
    k=tuple((a,merge(q)) for a,q in sorted(t.items()))
    if k not in intern:
        intern[k]=len(table)
        table.append(dict(k))
    return intern[k]
root=merge(trie)
for v in V:
    cut=25-v
    layers=[{} for _ in range(25)]
    outs=[[] for _ in range(25)]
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
        u=(v+1+i)%26
        lab=dict(enumerate(R[v,u]))
        lab[6]=X[v,u]
        nxt=[new() for _ in outs[i+1]] if i<24 else [tight]
        incoming=[[] for _ in nxt]
        support={r:[] for r in lab}
        for z,edges in zip(now,outs[i]):
            arcs=[]
            for r,k in edges:
                a=new()
                F.extend([[-a,z],[-a,lab[r]],[-a,nxt[k]]])
                arcs.append(a)
                incoming[k].append(a)
                support[r].append(a)
            F.append([-z,*arcs])
        for z,arcs in zip(nxt,incoming): F.append([-z,*arcs])
        for r,arcs in support.items(): F.append([-tight,-lab[r],*arcs])
        now=nxt
    diagram.cache_clear()

first,last,mid={},{},{}
slots=[]
for j in range(1,26):
    col=[X[i,j] for i in range(j)]
    slots.extend(total(col,2))
    for i,x in enumerate(col):
        lo,hi=OR(col[:i]),OR(col[i+1:])
        first[i,j]=AND(x,-lo)
        last[i,j]=AND(x,-hi)
        mid[i,j]=AND(x,lo,hi) if 0<i<j-1 else no
for i in range(1,24):
    row=[mid[i,j] for j in range(i+2,26)]
    slots.append(OR(row))
    amo(row)
assert len(slots)==72
missing=total([-x for x in slots],8)
excess=total([q for d in D for q in d[5:19]],15)
deficit=total([-z[i] for vs in sz for z in vs for i in range(4)],15)
high=total([d[5] for d in D],15)

# Every blue K4 a<b<c<d has a=first(d), b=last(c), and d=middle(b).
# Thus c uniquely identifies a K4. Index ALL such cliques by c.
C=range(2,25)
active={c:new() for c in C}
A,B,E,H={},{},{},{}
for c in C:
    for u in V:
        A[c,u]=new() if u<c-1 else no
        B[c,u]=AND(active[c],last[u,c]) if 0<u<c else no
        E[c,u]=new() if u>c else no
    aa=[A[c,u] for u in range(c-1)]
    bb=[B[c,u] for u in range(1,c)]
    dd=[E[c,u] for u in range(c+1,26)]
    for opts in (aa,bb,dd):
        F.append([-active[c],*opts])
        for x in opts: F.append([-x,active[c]])
    amo(aa)
    amo(dd)
    for b in range(1,c):
        for d in range(c+1,26):
            F.append([-B[c,b],-E[c,d],mid[b,d]])
    for a in range(c-1):
        for d in range(c+1,26):
            F.append([-A[c,a],-E[c,d],first[a,d]])
        for b in range(1,c):
            if b<=a: F.append([-A[c,a],-B[c,b]])
            else: F.append([-A[c,a],-B[c,b],X[a,b]])
        F.append([-A[c,a],X[a,c]])
    for d in range(c+1,26): F.append([-E[c,d],X[c,d]])
    for u in V:
        H[c,u]=(active[c] if u==c else
                OR([q for q in (A[c,u],B[c,u],E[c,u]) if q!=no]))

for a,b,c,d in combinations(V,4):
    q=[-X[a,b],-X[a,c],-X[a,d],-X[b,c],-X[b,d],-X[c,d]]
    for t in (active[c],A[c,a],B[c,b],E[c,d],first[a,d],last[b,c],mid[b,d]):
        F.append([*q,t])

# At most e=14 excess. If there are h high vertices, a high vertex
# has degree at most 5+e-(h-1); a tight vertex has degree 5. Thus
# EVERY vertex has at least 20-e tight RED neighbours. Each such
# neighbour partitions its red neighbourhood into five disjoint K4s.
for u in V:
    F.append([H[c,u] for c in C if H[c,u]!=no])

# There exists a packing of SIX K4s: take a tight v, any blue K4
# containing v, and the five K4s covering its red neighbours.
pack={c:new() for c in C}
for c in C: F.append([-pack[c],active[c]])
for q in exact(total(list(pack.values()),7),6): F.append([q])
for u in V:
    amo([AND(pack[c],H[c,u]) for c in C if H[c,u]!=no])

# For every root v, each full rank class must equal one of the
# globally indexed K4s. Select its third vertex c, without fixing
# a clique or deciding any colour. Conditional equality of the four
# selected members' ranks is enough because rank capacity is four.
for v in V:
    for r in range(5):
        full=sz[v][r][3]
        opts=[]
        for c in C:
            if v==c: continue
            z=new()
            opts.append(z)
            F.extend([[-z,full],[-z,active[c]],[-z,R[v,c][r]],[-z,-H[c,v]]])
            for u in V:
                if u not in (v,c) and H[c,u]!=no:
                    F.append([-z,-H[c,u],R[v,u][r]])
        F.append([-full,*opts])

hint25={(i,j) for i,j in pairs if j<25 and j-i<=3}
hint25.update((i-1,j-1) for i,j in [(1,5),(1,24),(2,24),(2,25)])
hint25.difference_update((i-1,j-1) for i,j in [(2,4),(2,5),(21,24),(22,24)])
hint=[X[i,j] if (i,j) in hint25 or (j==25 and j-i<=3) else -X[i,j] for i,j in pairs]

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
            if added%1000==0 and monotonic()>stop: return "interrupted check",added

print("base vars/clauses",nv,len(F),"setup",round(monotonic()-start,2),flush=True)
for m,budget in [(69,61),(72,45),(70,55),(71,50)]:
    if end-monotonic()<8: break
    e=2*m-130
    units=exact(missing,72-m)+exact(excess,e)+exact(deficit,e)+[-high[e]]
    units += [-d[5+e] for d in D]
    if m==72: units+=slots
    with Solver(name="g4",bootstrap_with=F,with_proof=True) as S:
        for x in units: S.add_clause([x])
        S.set_phases(hint)
        timer=Timer(max(1,min(budget,end-monotonic()-3)),S.interrupt)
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
        print("m",m,"proof",digest,check(units,proof,min(end,monotonic()+120)),flush=True)
        del proof
```
