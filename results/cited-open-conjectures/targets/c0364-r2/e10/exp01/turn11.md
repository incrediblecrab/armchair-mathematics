```python
from itertools import product, permutations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from pysat.solvers import Solver

start = monotonic()
P = [(i,j) for j in range(9) for i in range(9-j)]
ix = {p:k for k,p in enumerate(P)}
inside = [k for k,(i,j) in enumerate(P) if i*j*(8-i-j)]
dirs = ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
edges,R = [],[]
for k,(i,j) in enumerate(P):
    S = [ix.get((i+x,j+y)) for x,y in dirs]
    for a in range(3):
        q,u,v = S[a],S[a-1],S[a+1]
        if None not in (q,u,v):
            row = np.zeros(45,dtype=np.int64)
            row[[k,q]],row[[u,v]] = 1,-1
            R.append(row)
            edges.append((k,q))
R=np.array(R)
D=R[:,inside]
ei={frozenset((P[i],P[j])):k for k,(i,j) in enumerate(edges)}
def edge(p,q): return ei[frozenset((p,q))]
def rot(p,s):
    i,j=p
    for _ in range(s): i,j=8-i-j,i
    return i,j
def bits(x):
    while x:
        a=x&-x
        yield a.bit_length()-1
        x-=a
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

tiles=((0,0,0),(1,1,1),(0,1,2),(1,2,0),(2,0,1))
@lru_cache(None)
def strips(j,b):
    ans=[]
    def walk(i,l0,top,last,m):
        for bot,d,l in tiles:
            if bot!=b[i]: continue
            if i==0:
                if l==2: continue
                ext,left=(),l
            else:
                ext=next(((t,) for a,t,c in tiles if a==l and c==last),None)
                if ext is None: continue
                left=l0
            h=m
            if bot==2: h|=1<<edge((i,j),(i+1,j))
            if l==2: h|=1<<edge((i,j),(i,j+1))
            if d==2:
                if i+1==len(b): continue
                h|=1<<edge((i+1,j),(i,j+1))
            if i+1==len(b): ans.append((top+ext,left,d,h))
            else: walk(i+1,left,top+ext,d,h)
    walk(0,0,(),None,0)
    return ans
puzzles={}
def fill(bot,j,b,left,right,m):
    if not b:
        key=bot,right,left
        old=puzzles.get(key)
        puzzles[key]=(1,m) if old is None else (old[0]+1,old[1])
        return
    for top,l,r,dm in strips(j,b):
        assert not m&dm
        fill(bot,j+1,top,left|(l<<(7-j)),right|(r<<j),m|dm)
for bot in range(256):
    fill(bot,0,tuple((bot>>i)&1 for i in range(8)),0,0,0)
horn=[]
for b,(cnt,m) in puzzles.items():
    if cnt!=1 or not m: continue
    w=np.zeros(45,dtype=np.int64)
    for s,bb in enumerate(b):
        for j in bits(bb):
            w[ix[rot((j,0),s)]]-=1
            w[ix[rot((j+1,0),s)]]+=1
    assert np.array_equal(R[list(bits(m))].sum(axis=0),w)
    horn.append(m)
assert len(horn)==8499
hm=(1<<64)-1
H0=np.array([m&hm for m in horn],dtype=np.uint64)
H1=np.array([m>>64 for m in horn],dtype=np.uint64)
def missed(u):
    return np.flatnonzero(((H0&np.uint64(u&hm))==0)&((H1&np.uint64(u>>64))==0))
def lit(i,h): return 1+int(i)+(h-1)*84
def gap(i): return 169+int(i)
base=[[-lit(i,2),lit(i,1)] for i in range(84)]
for k in inside:
    i,j=P[k]
    sp=[edge((i,j),(i+x,j+y)) for x,y in dirs]
    for a,b,c,d in ((0,5,2,3),(2,1,4,5),(4,3,0,1)):
        z=tuple(sp[x] for x in (a,b,c,d))
        assert np.array_equal(R[z[0]]+R[z[1]],R[z[2]]+R[z[3]])
        for a,b,c,d in (z,(z[2],z[3],z[0],z[1])):
            for x,y in product(range(3),repeat=2):
                lo=([-lit(a,x)] if x else [])+([-lit(b,y)] if y else [])
                for k in range(max(1,x+y-1),min(2,x+y)+1):
                    base.append(lo+[lit(c,k),lit(d,x+y+1-k)])
for s,j in product(range(3),range(7)):
    k=ix[rot((j+1,0),s)]
    a,b=[lit(i,1) for i,e in enumerate(edges) if k in e]
    f=gap(s*7+j)
    base.extend(([-f,a,b],[-a,f],[-b,f]))

# All variables in the master refer to a single lexicographically least
# anchor; clauses never assume that the ternary library contains all moves.
adj=[]
for k in inside:
    i,j=P[k]
    adj.append(sum(1<<l for l,t in enumerate(inside) if
                   (P[t][0]-i,P[t][1]-j) in dirs))
cuts=set()
def demand(z):
    y=-(D@np.array(z,dtype=np.int64))
    assert 0<max(y)<=2
    return pack(y>0)|(pack(y>=2)<<84)
def block(t): return [-(i+1) for i in bits(t)]
patch={1<<i for i in range(21)}
for size in range(1,6):
    nxt=set()
    for m in sorted(patch):
        z=[-((m>>i)&1) for i in range(21)]
        cuts.add(demand(z))
        nb=0
        for i in bits(m): nb|=adj[i]
        nxt.update(m|(1<<i) for i in bits(nb&~m))
    patch=nxt
base += [block(t) for t in sorted(cuts)]
hclauses=[[lit(i,1) for i in bits(m)] for m in horn]

# Oracle: all physical ternary displacements. First seek a lex-decreasing
# move, then (if none exists) enumerate distinct nonzero moves. In particular
# this handles high-dimensional fibers without ever constructing a 3^d grid.
def ge0(i): return 169+int(i)
def ge1(i): return 190+int(i)
def off(i,v):
    return [ge0(i)] if v==-1 else [-ge1(i)] if v==1 else [-ge0(i),ge1(i)]
mc=[[-ge1(i),ge0(i)] for i in range(21)]
mc.append([l for i in range(21) for l in (-ge0(i),ge1(i))])
neg=211
for i in range(21):
    mc.append([-neg,-ge1(i)]+[l for j in range(i) for l in (-ge0(j),ge1(j))])
for j,row in enumerate(D):
    ids=np.flatnonzero(row)
    for vals in product((-1,0,1),repeat=len(ids)):
        h=-sum(int(row[i])*v for i,v in zip(ids,vals))
        if h>0: mc.append([l for i,v in zip(ids,vals) for l in off(i,v)]+([lit(j,h)] if h<=2 else []))
ms=None
calls=0
def separate(s):
    global ms,calls
    if calls%128==0:
        if ms is not None: ms.delete()
        ms=Solver(name="g4",bootstrap_with=mc)
        ms.set_phases([v for i in range(21) for v in (ge0(i),-ge1(i))])
    calls+=1
    sel=212+calls%128
    aa=[sel]+[lit(i,k) if s[i]>=k else -lit(i,k) for k in (1,2) for i in range(84)]
    demands=[]
    lower=True
    try:
        for _ in range(12):
            if not ms.solve(assumptions=aa+([neg] if lower else [])):
                if demands or not lower: break
                lower=False
                continue
            md=ms.get_model()
            z=tuple(int(md[ge0(i)-1]>0)+int(md[ge1(i)-1]>0)-1 for i in range(21))
            assert any(z) and (not lower or next(x for x in z if x)<0)
            assert np.all(s+D@np.array(z)>=0)
            demands.append(demand(z))
            ms.add_clause([-sel]+[l for i,v in enumerate(z) for l in off(i,v)])
    finally:
        ms.add_clause([-sel])
    if lower: return demands
    return [demands[0]|demands[1]|t for t in demands[2:]] if len(demands)>=3 else []

rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def cat(p): return p[0]|p[1]<<7|p[2]<<14
def cost(m):
    b=[0]+[j+1 for j in bits(m)]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(b,b[1:]))
C=list(map(cost,range(128)))
pats=[p for p in combinations_with_replacement(range(128),3) if p<=tuple(sorted(rev[m] for m in p))]
masks=np.array([cat(p) for p in pats],dtype=np.int32)
dims=np.array([21-sum(C[m] for m in p) for p in pats],dtype=np.int16)
covered=np.zeros(len(pats),dtype=bool)
sparse6=[(4,47,127),(4,55,127),(8,31,127),(8,43,127),(8,53,127),(8,54,127),(57,57,69)]
order=[pats.index(p) for p in sparse6]
order += np.flatnonzero(dims==7).tolist()
order += np.flatnonzero(dims>=8).tolist()
diag=Counter()
cc=Counter()
corelist=[]
def expand_core(core):
    a=sum(1<<(l-169) for l in core if l>0)
    b=sum(1<<(-l-169) for l in core if l<0)
    assert a&b==0
    pa=[(a>>(7*i)&127,b>>(7*i)&127) for i in range(3)]
    result=set()
    for seq in (pa,[(rev[x],rev[y]) for x,y in pa]):
        for p in permutations(seq):
            result.add((cat([v[0] for v in p]),cat([v[1] for v in p])))
    return result

sh=Solver(name='g4',bootstrap_with=base+hclauses)
print("Initial connected lex cuts:",len(cuts),"; Horn constraints:",len(hclauses),flush=True)
attempts=0
for no in order:
    if monotonic()-start>252: break
    if covered[no]: continue
    p=pats[no]
    m=int(masks[no])
    ass=[gap(i) if m>>i&1 else -gap(i) for i in range(21)]
    attempts+=1
    status="iteration budget"
    for it in range(256 if p in sparse6 else 80):
        sh.conf_budget(16000 if p in sparse6 else 3500)
        res=sh.solve_limited(assumptions=ass)
        if res is None:
            status="SAT budget"
            break
        if not res:
            core=sh.get_core() or []
            assert all(l in ass for l in core)
            # Shrink assumption cores briefly; an inconclusive solve never
            # removes an assumption. Earlier global cuts remain valid.
            for l in list(core):
                if l not in core: continue
                trial=[x for x in core if x!=l]
                sh.conf_budget(120)
                if sh.solve_limited(assumptions=trial) is False:
                    core=sh.get_core() or []
            for a,b in expand_core(core):
                covered |= ((masks&a)==a)&((masks&b)==0)
                sh.add_clause([-gap(i) for i in bits(a)]+[gap(i) for i in bits(b)])
            cc[len(core)]+=1
            corelist.append((p,tuple(core)))
            status="excluded"
            break
        val=np.array(sh.get_model()[:168])>0
        assert not len(missed(pack(val[:84])))
        s=val[:84].astype(np.int64)+val[84:168]
        new=separate(s)
        if not new:
            status="ternary relaxation survives"
            break
        assert any(t not in cuts for t in new)
        for t in new:
            if t not in cuts:
                cuts.add(t)
                sh.add_clause(block(t))
        diag["oracle refinements"]+=1
    diag[status]+=1
    if p in sparse6 or attempts%100==0:
        print("attempt",attempts,p,status,"covered 6/7/8+",[int(covered[dims==6].sum()),
              int(covered[dims==7].sum()),int(covered[dims>=8].sum())],
              "cuts",len(cuts),"seconds",round(monotonic()-start,1),flush=True)
print("Certified cores by size",dict(cc),"outcomes",dict(diag),"seed six unresolved",
      [p for p in sparse6 if not covered[pats.index(p)]],
      "coverage by nominal dimension",[(d,int(covered[dims==d].sum()),int((dims==d).sum()))
      for d in range(4,22)],"first three core witnesses",corelist[:3],flush=True)
sh.delete()
if ms is not None: ms.delete()
```
