```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# Close the one missing P5-premise audit. No other P5 exclusion, forced
# type, or conclusion for a claw/C4/diamond/K4 is assumed. A relation
# literal means that SOME distinct copies realize that edge/nonedge.
# Both relations on the same pair of types may be true.
start=time.monotonic()
def graph(n,es):
    a=[0]*n
    for i,j in es:a[i]|=1<<j;a[j]|=1<<i
    return tuple(a)
def code(a,q):
    return sum(((a[x]>>y)&1)<<i for i,(x,y) in enumerate(C(q,2)))
def bits(m):
    while m:
        u=m&-m;yield u.bit_length()-1;m-=u
def pack(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
def ext(a,t):
    b=len(a)
    return tuple(x|(((t>>i)&1)<<b) for i,x in enumerate(a))+(t,)
F=np.zeros((1024,32),bool);F2=np.zeros((2,64,16,16),bool)
for p in permutations(range(6)):
    a=graph(6,zip(p,p[1:]))
    F[code(a,range(5)),a[5]&31]=1
    F2[(a[4]>>5)&1,code(a,range(4)),a[4]&15,a[5]&15]=1
bad4={code(graph(4,es),p) for es in
      [[(0,1),(1,2),(2,3)],[(0,1),(1,2),(2,0),(0,3)]] for p in permutations(range(4))}
@lru_cache(None)
def pr(b,q):
    t=np.arange(1<<b,dtype=np.int32)
    return sum(((t>>v)&1)<<i for i,v in enumerate(q))
@lru_cache(None)
def cops(b):
    cs=list(CR(range(b),3));return cs,{c:i for i,c in enumerate(cs)}
def singles(a):
    b=len(a);T=np.arange(1<<b,dtype=np.int32);ok=T&31!=0
    for q in C(range(b),5):
        h=code(a,q)
        if F[h].any():ok&=~F[h,pr(b,q)]
    return T[ok]
def pairs(a,T):
    P=np.ones((2,len(T),len(T)),bool)
    for q in C(range(len(a)),4):
        ff=F2[:,code(a,q)]
        if ff.any():
            u=pr(len(a),q)[T];P&=~ff[:,u[:,None],u[None,:]]
    return P
root=graph(6,[(0,1),(1,2),(2,3),(3,4)])
T0=singles(root);n=len(T0);ID=np.full(64,-1,int);ID[T0]=np.arange(n)
R=pairs(root,T0);active=np.ones(n,bool)
sv=Solver(name="g4");seen=set();count=Counter()
def add(guard,S,tag):
    S=frozenset(S)
    if guard in S:return
    q=(guard,S)
    if q in seen:return
    seen.add(q);count[tag]+=1
    sv.add_clause(([-guard] if guard else [])+list(S))
Z=np.zeros((2,n,n),int);last=n
for e in range(2):
    for i,j in CR(range(n),2):
        if R[e,i,j]:
            last+=1;Z[e,i,j]=Z[e,j,i]=last
            sv.add_clause([-last,i+1]);sv.add_clause([-last,j+1])
for i,j in C(range(n),2):
    sv.add_clause([-i-1,-j-1]+[int(k) for k in Z[:,i,j] if k])
print("singleton P5 root types / possible distinct-copy relation literals",n,last-n,flush=True)

def visit(pins,guard):
    a=root
    for u in pins:a=ext(a,u)
    b=len(a);fp=(1<<b)-1;T=singles(a);ids=ID[T&63]
    ok=active[ids].copy()
    for k,t in enumerate(pins):
        ok&=R[(T>>(6+k))&1,ID[t&63],ids]
    T=T[ok];ids=ids[ok];nt=len(T);full=(1<<(b+nt))-1
    P=pairs(a,T)&R[:,ids[:,None],ids[None,:]]
    n1=[m|pack((T>>i)&1)<<b for i,m in enumerate(a)]
    cl=[m|1<<i for i,m in enumerate(n1)]
    n0=[full&~m for m in cl]
    for j,t in enumerate(T):
        n1.append(int(t)|pack(P[1,j])<<b)
        cl.append(n1[-1]|1<<(b+j))
        n0.append((fp^int(t))|pack(P[0,j])<<b)
    groups=[[int(i)+1 for i in ids]]
    for k,t in enumerate(pins):
        groups.append([int(z) for z in Z[(T>>(6+k))&1,ID[t&63],ids]])
    def require(m,tag):
        if m&fp:return True
        bts=list(bits(m>>b))
        for group in groups:add(guard,(group[i] for i in bts),tag)
        return bool(bts)
    for i,j in permutations(range(b),2):
        if not require(n1[i]&~cl[j],"fold"):return
    for q in C(range(b),4):
        if code(a,q) in bad4:
            m=full
            for i in q:m&=~cl[i]
            if not require(m,"P4/paw"):return
    cs,ix=cops(b);step=[tuple(bits(m|1<<i)) for i,m in enumerate(a)]
    L=[full&~(cl[i]|cl[j]|cl[k]) for i,j,k in cs]
    if not all(L):add(guard,[],"dominating triple");return
    M=[tuple({ix[tuple(sorted(t))] for t in product(*(step[i] for i in c))}) for c in cs]
    while True:
        pre={}
        for m in set(L):
            v=0
            for j in bits(m):v|=cl[j]
            pre[m]=v
        rr=[pre[m] for m in L];N=[]
        for i,ds in enumerate(M):
            w=L[i]
            for j in ds:
                w&=rr[j]
                if not w:add(guard,[],"game");return
            N.append(w)
        if L==N:break
        L=N
    for w in set(L):require(w,"game opening")
    for u,v in C(range(b),2):
        anti=full&~(cl[u]|cl[v]);cover=0;satisfied=False
        for i in bits(anti):
            for j in bits(anti&n1[i]&~((1<<i)-1)):
                x=anti&n1[i]&n0[j];y=anti&n1[j]&n0[i]
                if not x or not y:continue
                choices=[]
                if i>=b:choices.append(1<<i)
                if j>=b:choices.append(1<<j)
                if not x&fp:choices.append(x)
                if not y&fp:choices.append(y)
                if not choices:satisfied=True;break
                cover|=min(choices,key=int.bit_count)
            if satisfied:break
        if not satisfied and not require(cover,"two guards"):return

def refresh():
    global active,R
    active=np.array([sv.solve(assumptions=[i+1]) for i in range(n)])
    for e in range(2):
        for i,j in CR(range(n),2):
            if R[e,i,j] and not sv.solve(assumptions=[int(Z[e,i,j])]):
                R[e,i,j]=R[e,j,i]=False
def show(label,done):
    print(label,"tested",done,"SAT",sv.solve(),"clauses",len(seen),
          "seconds",round(time.monotonic()-start,1),flush=True)
for rnd in range(3):
    before=len(seen);visit((),0);done=0
    for i,t in enumerate(T0):
        if not sv.solve():break
        if active[i] and sv.solve(assumptions=[i+1]):
            visit((int(t),),i+1);done+=1
    show(("single",rnd+1),done)
    if not sv.solve():break
    refresh()
    arr=[(i,j,e) for i,j in CR(range(n),2) for e in (0,1) if R[e,i,j]]
    sv.solve()
    model=set(sv.get_model())
    arr.sort(key=lambda t:(int(Z[t[2],t[0],t[1]]) not in model,
                           -(int(T0[t[0]]&32!=0)+int(T0[t[1]]&32!=0)),t))
    done=0
    for i,j,e in arr:
        if time.monotonic()-start>270 or not sv.solve():break
        z=int(Z[e,i,j])
        if sv.solve(assumptions=[z]):
            visit((int(T0[i]),int(T0[j])|(e<<6)),z);done+=1
    show(("pair",rnd+1),done)
    if not sv.solve() or time.monotonic()-start>265:break
    refresh()
    print("remaining types / relation options",int(active.sum()),
          sum(R[e,i,j] for e in (0,1) for i,j in CR(range(n),2)),flush=True)
    if len(seen)==before:break
print("one clique antineighbor audit:","UNSAT" if not sv.solve() else "unresolved",
      "obligations",dict(count),flush=True)
sv.delete()
```
