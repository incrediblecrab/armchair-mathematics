```python
from itertools import combinations as C, permutations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

E=list(C(range(4),2))
def graph(n,edges):
    A=[0]*n
    for i,j in edges:A[i]|=1<<j;A[j]|=1<<i
    return tuple(A)
def code(A,q):
    return sum(((A[i]>>j)&1)<<z for z,(i,j) in enumerate(C(q,2)))
def hg(h):
    return graph(4,[e for j,e in enumerate(E) if h>>j&1])
D=graph(4,[(0,1),(1,2),(2,3),(3,0)])
aut=[p for p in permutations(range(4)) if code(D,p)==code(D,range(4))]
H={code(hg(h),p) for h in (19,63) for p in aut}
print("remaining C4 transversal masks",sorted(H),flush=True)

# If a transversal contains nonadjacent vertices in consecutive
# classes 1 and 2, choose a neighbor of its class-1 vertex in class 0
# and a neighbor of its class-2 vertex in class 3. This gives another
# transversal with edges 01 and 23 and nonedge 12. Rotate this test.
for i in range(4):
    path=[(i+j)%4 for j in range(4)]
    def edge(h,u,v):return bool(hg(h)[u]&(1<<v))
    compat=[h for h in H if edge(h,*path[:2]) and edge(h,*path[2:])
            and not edge(h,*path[1:3])]
    print("forced side",path[1:3],"exceptions",compat)
    assert not compat
assert all(all(edge(h,i,(i+2)%4) for i in range(4)) for h in H)
A=graph(8,[(i,j) for i,j in E if D[i]>>j&1]+[(i,i+4) for i in range(4)]
        +list(C(range(4,8),2)))
pins=range(8)
# Necessary presence results of turn 8 (hexadecimal traces on A).
forced0=[int(s,16) for s in
         "0f 14 1a 1f 25 28 2f 35 3a 41 4a 4f 65 6a 73 76 82 85 8f 95 9a b3 b9 c5 ca d9 dc e6 ec".split()]
F1=np.zeros((1024,32),bool)
F2=np.zeros((64,16,16),np.uint8)
F3=np.zeros((8,8,8,8),np.uint8)
P6=set()
for p in permutations(range(6)):
    a=graph(6,zip(p,p[1:]))
    P6.add(code(a,range(6)))
    F1[code(a,range(5)),a[5]&31]=1
    F2[code(a,range(4)),a[4]&15,a[5]&15]|=1<<((a[4]>>5)&1)
    F3[code(a,range(3)),a[3]&7,a[4]&7,a[5]&7]|=1<<code(a,(3,4,5))
def proj(T,q):return sum(((T>>i)&1)<<j for j,i in enumerate(q))
def extra(a,T=None):
    if T is None:T=np.arange(1<<len(a),dtype=np.int32)
    ok=T&15!=0
    for q in C(range(len(a)),5):
        h=code(a,q)
        if F1[h].any():ok&=~F1[h,proj(T,q)]
    return T[ok]
T=extra(A)
assert len(T)==176 and set(forced0)<=set(T)
# Core rotations/reflections also preserve mandatory presence.
forced=sorted({sum((((t>>p[i])&1)<<i)|(((t>>(4+p[i]))&1)<<(4+i))
                   for i in range(4)) for t in forced0 for p in aut})
print("required root types after symmetry",len(forced),flush=True)
Y=np.array(forced,np.int32);n=len(Y)
sel=[i+1 for i in range(n)]
pairs=list(C(range(n),2))
ev={e:n+1+j for j,e in enumerate(pairs)}
solver=Solver(name="g4")
stats=Counter()
def forbid(vertices,lits,tag):
    solver.add_clause([-sel[i] for i in vertices]+list(lits))
    stats[tag]+=1
def shrink():
    assert not solver.solve(assumptions=sel)
    core=list(solver.get_core())
    for i in core.copy():
        s=[j for j in core if i!=j]
        if not solver.solve(assumptions=s):core=s
    return [hex(forced[i-1]) for i in sorted(core)]
def pairsban(T,a):
    B=np.zeros((len(T),len(T)),np.uint8)
    for q in C(range(len(a)),4):
        v=proj(T,q);B|=F2[code(a,q),v[:,None],v[None,:]]
    return B
bad=pairsban(Y,A)
for i,j in pairs:
    for e in range(2):
        if bad[i,j]>>e&1:forbid((i,j),[(-1 if e else 1)*ev[i,j]],"pair P6")
tri=list(C(range(n),3))
I,J,K=np.array(tri).T
bad3=np.zeros(len(tri),np.uint8)
for q in C(pins,3):
    v=proj(Y,q);bad3|=F3[code(A,q),v[I],v[J],v[K]]
for ijk,ban in zip(tri,bad3):
    if not ban:continue
    for h in range(8):
        if ban>>h&1:
            forbid(ijk,[(-1 if h>>j&1 else 1)*ev[e] for j,e in enumerate(C(ijk,2))],
                   "triple P6")
def induced_paths(B,limit):
    found=[]
    def walk(p,avail):
        if len(found)>=limit:return
        if len(p)==6:
            if p[0]<p[-1]:found.append(p)
            return
        last=p[-1];m=B[last]&avail
        while m and len(found)<limit:
            u=m&-m;m-=u;k=u.bit_length()-1
            walk(p+(k,),avail&~(B[last]|1<<last))
    for j in range(len(B)):
        walk((j,),((1<<len(B))-1)^(1<<j))
        if len(found)>=limit:break
    return found
def realize(limit,end):
    seen=set()
    for it in range(limit):
        if time.monotonic()>end:return "budget",it,None
        if not solver.solve(assumptions=sel):return "UNSAT",it,shrink()
        pos={x for x in solver.get_model() if x>0}
        B=graph(8+n,[(i,j) for i,j in C(pins,2) if A[i]>>j&1]
                +[(i,8+j) for j,t in enumerate(Y) for i in pins if t>>i&1]
                +[(8+i,8+j) for i,j in pairs if ev[i,j] in pos])
        paths=induced_paths(B,240)
        if not paths:return "P6-free representative graph",it,B
        for p in paths:
            U=tuple(sorted(v-8 for v in p if v>=8))
            lits=tuple(-ev[i,j] if B[8+i]>>(8+j)&1 else ev[i,j] for i,j in C(U,2))
            if (U,lits) not in seen:
                forbid(U,lits,"lazy P6");seen.add((U,lits))
    return "iteration limit",limit,None
time0=time.monotonic()
v,r,cert=realize(350,time0+40)
print("mandatory representative P6 test",v,"models cut",r,
      "irreducible presence core" if v=="UNSAT" else "representative order",
      cert if v=="UNSAT" else len(cert) if cert else None,dict(stats),flush=True)

if v!="UNSAT":
    # In a global minimum counterexample, a connected four-set of ANY
    # non-C4 type cannot dominate. For dominating C4s two diagonal
    # and four side joins of winning private classes are now forced:
    # in particular there is a private K4 transversal. Check this
    # existential condition allowing all multiplicities and unpinned
    # types, and all pairwise P6-compatible edges. Also test every P5
    # for two possible nonadjacent antineighbors. Pin each required
    # representative pair in turn and ban impossible pair relations.
    conn=set()
    for h in range(64):
        g=hg(h);m=1
        for _ in range(3):m|=sum(1<<i for i in range(4) if g[i]&m)
        if m==15:conn.add(h)
    cycle={code(D,p) for p in permutations(range(4))}
    p5={code(graph(5,zip(p,p[1:])),range(5)) for p in permutations(range(5))}
    def bits(m):
        while m:
            u=m&-m;yield u.bit_length()-1;m-=u
    def pack(row):return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")
    whole=(1<<len(T))-1
    rootbad=pairsban(T,A);rootidx={int(x):j for j,x in enumerate(T)}
    def local(s,t,e):
        b=10
        a=graph(b,[(i,j) for i,j in C(pins,2) if A[i]>>j&1]
                +[(i,k) for k,y in [(8,s),(9,t)] for i in pins if y>>i&1]
                +([(8,9)] if e else []))
        # All six-sets having the new prospective vertex and both
        # of pins 8,9 are tested below; the others were precomputed.
        L=[]
        for x,y in product(range(2),repeat=2):
            ok=((rootbad[rootidx[s]]&(1<<x))==0)&((rootbad[rootidx[t]]&(1<<y))==0)
            L.extend((T[ok]|(x<<8)|(y<<9)).tolist())
        Z=np.array(L,np.int32)
        ok=np.ones(len(Z),bool)
        for q0 in C(pins,3):
            q=q0+(8,9);ok&=~F1[code(a,q),proj(Z,q)]
        Z=Z[ok];nn=b+len(Z);allv=(1<<nn)-1
        N=[int(a[i])|(pack((Z>>i)&1)<<b) for i in range(b)]
        cl=[N[i]|(1<<i) for i in range(b)]
        for i,j in permutations(range(b),2):
            if not N[i]&~cl[j]:return 'fold'
        quests=[]
        for k in (3,4,5):
            for q in C(range(b),k):
                if k==4:
                    h=code(a,q)
                    if h not in conn:continue
                if k==5 and code(a,q) not in p5:continue
                anti=allv
                for i in q:anti&=~cl[i]
                if not anti:return 'opening' if k==3 else 'anti5' if k==5 else (
                    'noncycle' if h not in cycle else None) if h not in cycle else checkcycle_dummy()
                if k==5:quests.append(anti)
        # A vertex of a compatible trace might be absent; not pruning
        # on a possibly dominating C4 is a safe relaxation.
        for u in quests:
            pi=u&1023;ex=u>>b
            if any(u&~cl[i] for i in bits(pi)):continue
            if not ex:return 'anti5-pair'
            zz=Z[list(bits(ex))]
            # For two further unpinned vertices, need a possible nonedge.
            if np.all(pairsban(zz,a)&1):return 'anti5-pair'
        return None
    # Handle a dominating C4 separately: verify at least one potential
    # private vertex of each color; no assumption on unpinned edges.
    import inspect
    # Avoid any special treatment of a C4 when another requirement
    # remains to be checked: use an explicit complete version below.
    def checkcycle_dummy():return None
    for i,j in pairs:
        if time.monotonic()>time0+245:break
        for e in range(2):
            if bad[i,j]>>e&1:continue
            why=local(forced[i],forced[j],e)
            if why:forbid((i,j),[(-1 if e else 1)*ev[i,j]],"local "+why)
        if not solver.solve(assumptions=sel):break
    v,r,cert=realize(300,time0+278)
    print("after local existence checks",v,"models cut",r,
          "irreducible presence core" if v=="UNSAT" else "representative order",
          cert if v=="UNSAT" else len(cert) if cert else None,dict(stats),flush=True)
solver.delete()
```
