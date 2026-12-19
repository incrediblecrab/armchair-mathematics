```python
# Self-contained: do not assume files from another run persist.
from itertools import combinations as C2, combinations_with_replacement, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from time import monotonic
from hashlib import sha256
import struct
import numpy as np
from pysat.solvers import Solver

start = monotonic()
bits = [tuple(i for i in range(10) if m >> i & 1) for m in range(1024)]
def canon(n,L,aut=False):
    S = set(L)
    inc = [[x for x in L if x >> i & 1] for i in range(n)]
    twin = list(range(n))
    for j in range(n):
        for i in range(j):
            if twin[i]==i and len(inc[i])==len(inc[j]):
                t=(1<<i)|(1<<j)
                if all(x>>j&1 or (x^t) in S for x in inc[i]):
                    twin[j]=i
                    break
    best, orders = None, []
    def visit(P):
        nonlocal best
        while True:
            w=[0]*n
            for k,cell in enumerate(P):
                for i in cell: w[i]=1<<(4*k)
            val={x:sum(w[i] for i in bits[x]) for x in L}
            Q=[]
            for cell in P:
                buckets=defaultdict(list)
                for i in cell: buckets[tuple(sorted(val[x] for x in inc[i]))].append(i)
                Q.extend(buckets[t] for t in sorted(buckets))
            if len(Q)==len(P): break
            P=Q
        choices=[(len(v),k) for k,v in enumerate(P) if len({twin[i] for i in v})>1]
        if choices:
            _,k=min(choices)
            seen=set()
            for i in P[k]:
                if twin[i] not in seen:
                    seen.add(twin[i])
                    visit(P[:k]+[[i],[j for j in P[k] if j!=i]]+P[k+1:])
            return
        order=tuple(i for cell in P for i in cell)
        b={i:1<<k for k,i in enumerate(order)}
        key=tuple(sorted(sum(b[i] for i in bits[x]) for x in L))
        if best is None or key<best:
            best=key
            if aut: orders[:]=[order]
        elif aut and key==best: orders.append(order)
    visit([list(range(n))] if n else [])
    if not aut: return best
    gens=[]
    for order in orders[1:]:
        g=list(range(n))
        for i,j in zip(orders[0],order): g[i]=j
        gens.append(g)
    for j,i in enumerate(twin):
        if i!=j:
            g=list(range(n)); g[i],g[j]=j,i; gens.append(g)
    return gens

def sec(n,L):
    pairs={(1<<i)|(1<<j) for i,j in C2(range(n),2)}
    for x in L:
        pairs.difference_update((1<<i)|(1<<j) for i,j in C2(bits[x],2))
    return tuple(sorted(pairs|set(L)))

def extend(n,L):
    A=sec(n,L)
    idx={x:k for k,x in enumerate(A)}
    acts=[[1<<idx[sum(1<<g[i] for i in bits[x])] for x in A] for g in canon(n,L,True)]
    at=[[(k,x) for k,x in enumerate(A) if x>>i&1] for i in range(n)]
    @lru_cache(None)
    def marks(rem):
        if not rem: return (0,)
        t=rem&-rem
        ways=list(marks(rem^t))
        for k,x in at[t.bit_length()-1]:
            if x&rem==x: ways.extend((1<<k)|z for z in marks(rem^x))
        return tuple(ways)
    todo=set(marks((1<<n)-1))
    marks.cache_clear()
    while todo:
        h=min(todo); todo.remove(h); stack=[h]
        while stack:
            a=stack.pop()
            v=[]
            while a:
                t=a&-a; v.append(t.bit_length()-1); a^=t
            for g in acts:
                b=sum(g[k] for k in v)
                if b in todo: todo.remove(b); stack.append(b)
        yield tuple(sorted(x|(1<<n) if h>>k&1 else x for k,x in enumerate(A)
                           if h>>k&1 or x.bit_count()>=3))

levels=[[()]]
for n in range(9):
    levels.append(sorted({canon(n+1,z) for L in levels[-1] for z in extend(n,L)}))
assert len(levels[9])==384
marked=[]; D=[]; by=defaultdict(list)
for L in levels[9]:
    for child in extend(9,L):
        G=[x^512 for x in child if x&512]
        used=sum(G)
        G=tuple(sorted(G+[1<<i for i in range(9) if not used>>i&1]))
        A=tuple(x for x in sec(9,L) if all(x&g!=x for g in G))
        deg=tuple(sum(x>>i&1 for x in A) for i in range(9))
        if max(deg)>7: continue
        i=len(marked); marked.append((G,A)); D.append(deg)
        g=tuple(sorted(x.bit_count() for x in G))
        a=tuple(sorted(x.bit_count() for x in A))
        if max(g)<=6 and len(a)>=9: by[g,a].append(i)
assert len(marked)==41210

profiles=sorted(by)
gm=np.array([[g.count(k) for k in range(10)] for g,a in profiles],dtype=np.int64)
am=np.array([[a.count(k) for k in range(10)] for g,a in profiles],dtype=np.int64)
W=np.array([len(by[p]) for p in profiles],dtype=np.int64)
K=np.array([max(g) for g,a in profiles])
inc=am@np.arange(10)
I,J=np.triu_indices(len(profiles))
keep=(K[I]+K[J]>2)&(inc[I]+inc[J]<=81)
I,J=I[keep],J[keep]
def count():
    return int(np.where(I==J,W[I]*(W[I]+1)//2,W[I]*W[J]).sum())

def C(n,k): return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def ext(q):
    return {tuple(sorted(x.bit_count() for x in sec(q,L))) for L in levels[q]}
@lru_cache(None)
def score(N,m):
    def f(h):
        if h<2: return 0
        if not m: return 3-h
        return 4 if h==2 else 3 if h==3 else 4*(4-h)
    base=4*N if m else 3
    F=[f(h) for h in range(N+1)]
    for h in range(2,N+1):
        if 2*h<=N+1: continue
        q=N-h
        lb=f(h)+h*q*f(2)+min(sum(min(f(j),f(j+1)-j*f(2)) for j in a) for a in ext(q))
        if h<=N-(3 if m else 1): lb=max(base,lb)
        F[h]+=base-lb
    return base,F+[0]*12
for m in (0,1):
    for r in range(9,-1,-1):
        for b in range(9,-1,-1):
            for z in (0,1):
                N=r+b+z
                if N<(6 if m else 3): continue
                base,F=score(N,m)
                ow=C(8,r-1)*C(8,b-1)*F[2]
                def one(s,u):
                    gv=[]; av=[]
                    for k in range(10):
                        v=[C(k,j)*C(9-k,s-j) for j in range(k+1)]
                        gv.append(C(9,u)*sum(v[j]*F[j+z] for j in range(k+1)))
                        av.append(sum(v[j]*(C(8,u)*F[j]+C(8,u-1)*F[j+1]) for j in range(k+1))-k*ow)
                    return gm@gv+am@av
                keep=81*ow+one(r,b)[I]+one(b,r)[J]>=base*C(9,r)*C(9,b)
                I,J=I[keep],J[keep]
    print(("Melchior","Hirzebruch")[m],"profiles",len(I),"pairs",count(),flush=True)

# Relax each direction of ownership to packing the off-line sizes into nine
# nonempty bins. A bin at vertex v has capacity 9 - number of off-lines at v.
@lru_cache(None)
def pack(sizes,bins):
    if not sizes: return all(used for cap,used in bins)
    if len(sizes)<sum(not used for cap,used in bins): return False
    s=sizes[0]
    for i,(cap,used) in enumerate(bins):
        if cap<s or (i and bins[i]==bins[i-1]): continue
        new=tuple(sorted(bins[:i]+bins[i+1:]+((cap-s,True),)))
        if pack(sizes[1:],new): return True
    return False
sizes=[tuple(sorted((x.bit_count() for x in A),reverse=True)) for G,A in marked]
bins=[tuple(sorted((9-d,False) for d in deg)) for deg in D]
pmax=[max(g.bit_count() for g in G) for G,A in marked]
pairs=[]
for i,j in zip(I,J):
    P,Q=by[profiles[i]],by[profiles[j]]
    it=combinations_with_replacement(P,2) if i==j else ((a,b) for a in P for b in Q)
    for a,b in it:
        if pack(sizes[a],bins[b]) and pack(sizes[b],bins[a]):
            if (pmax[a],-a)<(pmax[b],-b): a,b=b,a
            pairs.append((a,b))
pairs.sort(key=lambda t:(-pmax[t[0]],-pmax[t[1]],t))
print("Capacity-screened superset:",len(pairs),sorted(Counter(pmax[a] for a,b in pairs).items()),
      "sha256",sha256(b''.join(struct.pack("<HH",*p) for p in pairs)).hexdigest(),flush=True)

def test(a,b,do_sweep,budget):
    G,A=marked[a]; H,B=marked[b]
    V=0; cnf=[]
    def var():
        nonlocal V
        V+=1; return V
    def amo(xs):
        cnf.extend([-u,-v] for u,v in C2(xs,2))
    def owners(lines,oppdeg):
        T=[]
        for x in lines:
            row=[var() if x.bit_count()<=9-d else 0 for d in oppdeg]
            lits=[v for v in row if v]
            cnf.append(lits); amo(lits); T.append(row)
        for j in range(9): cnf.append([row[j] for row in T if row[j]])
        return T
    U=owners(A,D[b]); T=owners(B,D[a])
    slack=81-sum(D[a])-sum(D[b])
    for i in range(9):
        for j in range(9):
            c=[u[j] for x,u in zip(A,U) if x>>i&1 and u[j]]
            c.extend(t[i] for x,t in zip(B,T) if x>>j&1 and t[i])
            amo(c)
            if not slack or D[a][i]==7 or D[b][j]==7: cnf.append(c)
    if do_sweep:
        inf=max(G,key=lambda x:(x.bit_count(),-x))
        ds=bits[inf]
        pts=[i for i in range(9) if not inf>>i&1]+list(range(9,18))
        PP=list(C2(pts,2))
        Aidx={(i,j):h for h,x in enumerate(A) for i in bits[x] for j in bits[x] if i!=j}
        Bidx={(i,j):h for h,x in enumerate(B) for i in bits[x] for j in bits[x] if i!=j}
        def samep(i,j):
            return ((i<9 and j<9 and any((x>>i)&(x>>j)&1 for x in G))
                    or (i>=9 and j>=9 and any((x>>(i-9))&(x>>(j-9))&1 for x in H)))
        def tie(d,i,j):
            if d==-1: return (1 if samep(i,j) else -1),0
            if j<9:
                return (1 if Aidx.get((i,j),-1)==Aidx[d,i] else -1),0
            if i<9: lit=U[Aidx[d,i]][j-9]
            else:
                h=Bidx.get((i-9,j-9))
                lit=0 if h is None else T[h][d]
            return (0,lit) if lit else (-1,0)
        # O[d][i,j] means projection(i) < projection(j). Transitivity of
        # the complementary non-strict relation forces a total preorder.
        O={}
        for d in (-1,)+ds:
            o=O[d]={}
            for i,j in PP:
                x=o[i,j]=var(); y=o[j,i]=var()
                cnf.append([-x,-y])
                typ,t=tie(d,i,j)
                if typ==1: cnf.extend(([-x],[-y]))
                elif typ==-1: cnf.append([x,y])
                else: cnf.extend(([x,y,t],[-x,-t],[-y,-t]))
            for i,j,k in permutations(pts,3):
                cnf.append([o[i,j],o[j,k],-o[i,k]])
        order={}
        for d,e in C2(ds,2):
            x=var(); order[d,e]=x; order[e,d]=-x
        for d,e,h in permutations(ds,3):
            cnf.append([-order[d,e],-order[e,h],order[d,h]])
        if len(ds)>1: cnf.append([order[ds[0],ds[1]]]) # reflect y -> -y
        for i,j in PP:
            if samep(i,j):
                # Same x: all finite slopes have the same strict comparison.
                cnf.append([O[ds[0]][i,j],O[ds[0]][j,i]])
                for e in ds[1:]:
                    for u,v in ((i,j),(j,i)):
                        x,y=O[ds[0]][u,v],O[e][u,v]
                        cnf.extend(([-x,y],[x,-y]))
            else:
                for u,v in ((i,j),(j,i)):
                    for d,e in permutations(ds,2):
                        # x_u < x_v, d < e: (y_v-y_u)-s(x_v-x_u)
                        # strictly decreases. A tie must reverse at d.
                        cnf.append([-O[-1][u,v],-order[d,e],O[d][u,v],O[e][v,u]])
    with Solver(name='g4',bootstrap_with=cnf) as s:
        s.conf_budget(budget)
        return s.solve_limited()

# Bounded runs count only explicit False as UNSAT. Interleave pencil sizes
# rather than allowing a large easy stratum to hide all the others.
buckets=defaultdict(list)
for p in pairs: buckets[pmax[p[0]]].append(p)
from itertools import zip_longest
todo=[p for row in zip_longest(*(buckets[k] for k in sorted(buckets,reverse=True))) for p in row if p is not None]
stats=Counter(); examples={}; done=0
for a,b in todo:
    if monotonic()-start>235: break
    v=test(a,b,False,1200)
    if v is False: outcome="owner-UNSAT"
    else:
        w=test(a,b,True,1800)
        outcome="sweep-UNSAT" if w is False else "sweep-SAT" if w is True else "unresolved"
    stats[pmax[a],outcome]+=1
    if outcome not in examples:
        examples[outcome]=(a,b,marked[a],marked[b])
    done+=1
    if done%400==0: print("Prefix",done,sorted(stats.items()),flush=True)
print("Joint search prefix",done,"of",len(todo),"; exact exclusions and non-exclusions:",sorted(stats.items()))
for label,p in examples.items(): print("First",label,"(IDs, then (p-groups,off-lines) as nine-bit masks):",p)
print("Elapsed",round(monotonic()-start,1))
```
