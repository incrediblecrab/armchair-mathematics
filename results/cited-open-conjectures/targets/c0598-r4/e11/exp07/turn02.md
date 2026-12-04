```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver

def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b

P=[p for p in product(range(3),repeat=4) if next((a for a in p if a),0)==1]
def form(p,q): return (p[0]*q[1]-p[1]*q[0]+p[2]*q[3]-p[3]*q[2])%3
def norm(p):
    t=next(a for a in p if a)
    return tuple(a*t%3 for a in p)
n=40; assert len(P)==n
gens=[]
for a in P:
    h=[P.index(norm(tuple((x+form(p,a)*y)%3 for x,y in zip(p,a)))) for p in P]
    gens.append(h)
stab=[h for h in gens if h[0]==0]
trans={0:list(range(n))}; todo=[0]
while todo:
    i=todo.pop()
    for h in gens:
        j=h[i]
        if j not in trans:
            trans[j]=[h[k] for k in trans[i]]; todo.append(j)
assert len(trans)==40
inv=[[trans[i].index(j) for j in range(n)] for i in range(n)]
A=[sum(1<<j for j in range(80) if i//2!=j//2 and
       (bool(form(P[i//2],P[j//2])) ^ ((i^j)&1))) for i in range(80)]
B=[a|1<<i for i,a in enumerate(A)]
ALL=(1<<80)-1
cycles=set()
def cyc(q,avail):
    k=len(q); u=q[-1]; nxt=avail&A[u]
    if k==5:
        for j in bits(nxt&A[0]): cycles.add(tuple(sorted(q+(j,))))
        return
    if k>=2: nxt &= ~A[0]
    for j in bits(nxt):
        cyc(q+(j,),avail & ~(3<<(j&~1)) & (~A[u] if k>=2 else ALL))
cyc((0,),ALL^3)
reps=[]
nr=len(cycles)
while cycles:
    q=min(cycles); reps.append(q); cycles.remove(q); stack=[q]
    while stack:
        t=stack.pop()
        def visit(u):
            z=tuple(sorted(u))
            if z in cycles: cycles.remove(z); stack.append(z)
        for h in stab: visit(2*h[j//2]+(j&1) for j in t)
        for j in t: visit(2*inv[j//2][k//2]+((j^k)&1) for k in t)
print("rooted C6 sets, orbit representatives:",nr,len(reps),flush=True)

def paths(S,limit=1):
    out=[]
    def extend(q,avail):
        u=q[-1]
        for j in bits(avail&A[u]):
            if len(q)==5:
                if q[0]<j:
                    out.append(q+(j,))
            else: extend(q+(j,),avail & ~A[u] & ~(1<<j))
            if len(out)>=limit: return
    for i in bits(S):
        extend((i,),S^(1<<i))
        if len(out)>=limit: break
    return out

def comp(S,i):
    K=T=1<<i
    while T:
        b=T&-T; T-=b
        add=A[b.bit_length()-1]&S&~K; K|=add; T|=add
    return K

def W3(S):
    ids=list(bits(S)); n=len(ids); full=(1<<n)-1
    nb=[sum(1<<j for j,u in enumerate(ids) if B[v]>>u&1) for v in ids]
    bb=np.array(nb,dtype=np.uint64)
    w=np.uint64(full)^(bb[:,None,None]|bb[None,:,None]|bb[None,None,:])
    ix=tuple(zip(*combinations_with_replacement(range(n),3)))
    luts=[]
    for start in range(0,n,8):
        tab=[0]*256
        for k in range(1,256):
            j=start+(k&-k).bit_length()-1
            tab[k]=tab[k&(k-1)]|(nb[j] if j<n else 0)
        luts.append(np.array(tab,dtype=np.uint64))
    history=[]
    while True:
        rows=w[ix].tolist()
        history.append((sum(x.bit_count() for x in rows),sum(x!=0 for x in rows)))
        e=np.zeros_like(w)
        for i,tab in enumerate(luts):
            e |= tab[((w>>(8*i))&255).astype(np.intp)]
        for ax in range(3):
            z=e.swapaxes(0,ax)
            e=np.stack([np.bitwise_and.reduce(z[list(bits(m))],axis=0) for m in nb]).swapaxes(0,ax)
        new=w&e
        if np.array_equal(new,w): return history
        w=new

def domain(q):
    F=sum(1<<i for i in q)
    U=F
    for j in range(80):
        if not (F>>(j^1))&1 and not paths(F|1<<j): U|=1<<j
    return F,U

roots=[]
for q in reps:
    F,U=domain(q)
    def possible(T):
        z=U
        for i in T: z&=~(B[i]|1<<(i^1))
        return z
    m=min(possible(T).bit_count() for T in combinations(q,3))
    roots.append((m,U.bit_count(),q,F,U))
print("root census (admissible signed literals, smallest triple witness pool):",
      sorted(Counter((z[1],z[0]) for z in roots).items()),flush=True)
start=monotonic(); stats=Counter(); found=0
for m,nu,q,F,U in sorted(roots,reverse=True):
    if not m: stats["forced triple"]+=1; continue
    local=monotonic()
    with Solver(name='g4') as sol:
        for i in q: sol.add_clause([i+1])
        for i in bits(U):
            if i%2==0 and U>>(i+1)&1: sol.add_clause([-i-1,-i-2])
        def cut(T):
            z=U
            for i in T: z&=~(B[i]|1<<(i^1))
            sol.add_clause([-i-1 for i in T]+[i+1 for i in bits(z)])
        for T in combinations(q,3): cut(T)
        while monotonic()-local<4 and monotonic()-start<180:
            if not sol.solve():
                stats["unsat roots"]+=1; break
            S=sum(1<<(i-1) for i in sol.get_model() if i>0)&U
            ps=paths(S,48)
            if ps:
                for p in ps: sol.add_clause([-i-1 for i in p])
                stats["path cuts"]+=len(ps); continue
            D=comp(S,q[0])
            if S!=D:
                boundary=0
                for i in bits(D): boundary|=A[i]
                for i in bits(S&~D):
                    sol.add_clause([-i-1]+[j+1 for j in bits(U&boundary&~D)])
                stats["disconnected"]+=1; continue
            bad=[T for T in combinations(bits(S),3) if not S&~(B[T[0]]|B[T[1]]|B[T[2]])]
            if bad:
                for T in bad: cut(T)
                stats["domination cuts"]+=len(bad); continue
            h=W3(S)
            print("connected P6-free gamma>=4: signed IDs",list(bits(S)),"cycle",q,
                  "W3 (safe states, nonempty rows)",h,flush=True)
            found+=1; break
        else: stats["unfinished roots"]+=1
    if found>=3 or monotonic()-start>=180: break
print("first-pass stats",dict(stats),"examples",found,flush=True)
```
