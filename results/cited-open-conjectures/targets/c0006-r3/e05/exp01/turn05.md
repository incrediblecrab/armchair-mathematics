```python
from itertools import combinations, product
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

start = monotonic()
end = start + 282
N = 26
V = range(N)
pairs = list(combinations(V,2))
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
    n=len(xs)//2
    a,b=total(xs[:n],k),total(xs[n:],k)
    o=[new() for _ in range(min(k,len(xs)))]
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

# For each tight vertex the five ranks all have size four. Enumerate
# clockwise words with a distinguished linear cut. Equal and inverted
# rank pairs force blue. A prefix's upper ranks plus the remaining
# members of a lower rank are a blue clique, giving the ballot filter.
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

# Minimal suffix DAG for the clockwise words, reading the marker at the
# wrap from vertex 26 to 1. A blank is a blue edge at the root and does
# not advance the DAG. No blue or red witness edge is fixed.
trie={}
for p,ws in enumerate(words):
    for w in sorted(ws):
        state=trie
        for l in (*w[:p],5,*w[p:]):
            state=state.setdefault(l,{})
intern={}
table=[]
def merge(t):
    k=tuple((a,merge(q)) for a,q in sorted(t.items()))
    if k not in intern:
        intern[k]=len(table)
        table.append(dict(k))
    return intern[k]
root=merge(trie)
assert not table[0]
print("tight language: cut-word pairs, union words, marked DAG nodes:",
      sum(map(len,words)),len(set.union(*words)),len(table),flush=True)

X,rank,ge={},{},{}
for a,b in pairs:
    x=X[a,b]=X[b,a]=new()
    g=[new() for _ in range(5)]
    opts=[x,*g]
    F.append(opts)
    F.extend([[-i,-j] for i,j in combinations(opts,2)])
    for i,j,gs in ((a,b,g),(b,a,g[::-1])):
        rank[i,j]=gs
        ge[i,j]=[-x]+[OR(gs[k:]) for k in range(1,5)]

# Complementary arc ranks: a clockwise all-red triangle forces each
# subarc rank strictly smaller than its containing arc rank.
for a,b,c in combinations(V,3):
    for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
        for t in range(5):
            F.append([X[k,i],-ge[i,j][t],-ge[j,k][4-t]])

for a,b,c,d,e in combinations(V,5):
    F.append([-X[a,e],-X[b,e],-X[b,d],-X[c,d]])

P={}
for i in V:
    for j in range(i+1,N):
        P[i,j,1]=-X[i,j]
        for h in range(2,min(5,j-i)+1):
            z=P[i,j,h]=new()
            for u in range(i+h-1,j):
                F.append([-P[i,u,h-1],X[u,j],z])
        for u in range(i+5,j):
            F.append([-P[i,u,5],X[u,j],X[i,j]])
for s in combinations(V,7):
    if all((s[i]-s[i-1])%N>=3 for i in range(7)):
        F.append([X[s[i-1],s[i]] for i in range(7)])

D=[]
sizes=[]
for v in V:
    cw=[(v+j)%N for j in range(1,N)]
    d=total([X[v,u] for u in cw],20)
    D.append(d)
    F.extend([[d[4]],[-d[19]]])
    vs=[]
    for r in range(5):
        z=total([rank[v,u][r] for u in cw],5)
        F.extend([[-z[4]],[d[5],z[3]]])
        vs.append(z)
    sizes.append(vs)

# Build a reduced, layered decision diagram on ACTUAL incident edge
# labels, eliminating impossible positions of blanks and of the cut.
# Bidirectional arc support propagates both rank and colour exclusions.
oldnv,oldnf=nv,len(F)
for v in V:
    cut=N-1-v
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
    rt=diagram(0,root)
    assert rt==0 and len(outs[0])==1
    tight=-D[v][5]
    now=[tight]
    for i in range(25):
        u=(v+1+i)%N
        labels={r:rank[v,u][r] for r in range(5)}
        labels[6]=X[v,u]
        nn=len(outs[i+1]) if i<24 else 1
        nxt=[new() for _ in range(nn)] if i<24 else [tight]
        incoming=[[] for _ in nxt]
        support={r:[] for r in labels}
        for z,edges in zip(now,outs[i]):
            arcs=[]
            for r,k in edges:
                a=new()
                F.extend([[-a,z],[-a,labels[r]],[-a,nxt[k]]])
                arcs.append(a)
                incoming[k].append(a)
                support[r].append(a)
            F.append([-z,*arcs])
        for z,arcs in zip(nxt,incoming):
            F.append([-z,*arcs])
        for r,arcs in support.items():
            F.append([-tight,-labels[r],*arcs])
        now=nxt
    diagram.cache_clear()
print("tight propagation extra vars/clauses:",nv-oldnv,len(F)-oldnf,flush=True)

# Global column extrema. In every blue K4 a<b<c<d, a is the FIRST
# blue left neighbour of d, and b is the LAST blue left neighbour of c.
# A violation extends that K4 to precisely the ordered blue AP5.
first,last={},{}
slots=[]
middle=[[] for _ in V]
for j in range(1,N):
    col=[X[i,j] for i in range(j)]
    slots.extend(total(col,2))
    for i,x in enumerate(col):
        lo,hi=OR(col[:i]),OR(col[i+1:])
        first[i,j]=-OR([-x,lo])
        last[i,j]=-OR([-x,hi])
        if 0<i<j-1:
            middle[i].append(-OR([-x,-lo,-hi]))
for a,b,c,d in combinations(V,4):
    clique=[-X[a,b],-X[a,c],-X[a,d],-X[b,c],-X[b,d],-X[c,d]]
    F.extend([clique+[first[a,d]],clique+[last[b,c]]])
for row in middle:
    if row:
        o=total(row,2)
        slots.append(o[0])
        if len(o)>1: F.append([-o[1]])
assert len(slots)==72
missing=total([-x for x in slots],8)
excess=total([q for d in D for q in d[5:19]],15)
deficit=total([-z[i] for vs in sizes for z in vs for i in range(4)],15)
high=total([d[5] for d in D],15)

hint25={(i,j) for i,j in pairs if j<25 and j-i<=3}
hint25.update((i-1,j-1) for i,j in [(1,5),(1,24),(2,24),(2,25)])
hint25.difference_update((i-1,j-1) for i,j in [(2,4),(2,5),(21,24),(22,24)])
hint=[X[i,j] if (i,j) in hint25 or (j==25 and j-i<=3) else -X[i,j] for i,j in pairs]

def verify_sat(model,m):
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

def rup(units,proof,stop):
    added=0
    with Solver(name="m22",bootstrap_with=F) as C:
        for x in units: C.add_clause([x])
        for line in proof+["0"]:
            if line.startswith("d"): continue
            q=list(map(int,line.split()))
            assert q.pop()==0
            ok,_=C.propagate(assumptions=[-x for x in q])
            if ok: return ("failed RUP",added+1)
            added+=1
            if not q: return ("checked to empty",added)
            C.add_clause(q)
            if added%1000==0 and monotonic()>stop: return ("interrupted check",added)

print("base vars/clauses",nv,len(F),"seconds",round(monotonic()-start,2),flush=True)
# Try the entire next edge-total branch first, then its sparse profiles
# if necessary. A high-count cutoff fixes no vertex identities.
solved=set()
for m,dmax,budget in [(67,4,50),(67,2,25),(72,14,30),(68,6,25),
                      (67,3,33),(69,8,22),(70,10,22),(71,12,22)]:
    if m in solved or end-monotonic()<5: continue
    e=2*m-130
    units=exact(missing,72-m)+exact(excess,e)+exact(deficit,e)+[-high[dmax]]
    units += [-d[5+e] for d in D]
    if m==72: units+=slots
    with Solver(name="g4",bootstrap_with=F,with_proof=True) as S:
        for x in units: S.add_clause([x])
        S.set_phases(hint)
        timer=Timer(max(1,min(budget,end-monotonic()-2)),S.interrupt)
        timer.start()
        try:
            ans=S.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("m",m,"high <=",dmax,"status",ans,"conflicts",S.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,2),flush=True)
        if ans is True:
            verify_sat(S.get_model(),m)
            break
        proof=S.get_proof() if ans is False else None
    if proof is not None:
        digest=sha256(("\n".join(proof)+"\n").encode()).hexdigest()
        result=rup(units,proof,min(end,monotonic()+70))
        print("m",m,"high <=",dmax,"proof",digest,result,flush=True)
        if result[0]=="checked to empty" and dmax==e: solved.add(m)
        del proof
```
