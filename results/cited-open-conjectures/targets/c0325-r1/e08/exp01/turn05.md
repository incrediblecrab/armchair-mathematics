```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from math import comb
from time import monotonic
from hashlib import sha256
from struct import pack as u16pair
import numpy as np
from pysat.solvers import Solver

start = monotonic()
bits = [tuple(i for i in range(12) if x >> i & 1) for x in range(4096)]

def canon(n,L,aut=False):
    S=set(L); inc=[[x for x in L if x>>i&1] for i in range(n)]
    twin=list(range(n))
    for j in range(n):
        for i in range(j):
            t=(1<<i)|(1<<j)
            if twin[i]==i and len(inc[i])==len(inc[j]) and all(x>>j&1 or (x^t) in S for x in inc[i]):
                twin[j]=i; break
    best=None; orders=[]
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
            _,k=min(choices); seen=set()
            for i in P[k]:
                if twin[i] not in seen:
                    seen.add(twin[i])
                    visit(P[:k]+[[i],[j for j in P[k] if j!=i]]+P[k+1:])
            return
        order=tuple(i for v in P for i in v)
        b={i:1<<k for k,i in enumerate(order)}
        key=tuple(sorted(sum(b[i] for i in bits[x]) for x in L))
        if best is None or key<best:
            best=key
            if aut: orders[:]=[order]
        elif aut and key==best: orders.append(order)
    visit([list(range(n))] if n else [])
    if not aut: return best
    gens=[]
    for o in orders[1:]:
        g=list(range(n))
        for i,j in zip(orders[0],o): g[i]=j
        gens.append(g)
    for j,i in enumerate(twin):
        if i!=j:
            g=list(range(n)); g[i],g[j]=j,i; gens.append(g)
    return gens

def sec(n,L):
    pairs={(1<<i)|(1<<j) for i,j in C(range(n),2)}
    for x in L:
        pairs.difference_update((1<<i)|(1<<j) for i,j in C(bits[x],2))
    return tuple(sorted(pairs|set(L)))

def extend(n,L):
    A=sec(n,L); idx={x:k for k,x in enumerate(A)}
    acts=[[1<<idx[sum(1<<g[i] for i in bits[x])] for x in A] for g in canon(n,L,True)]
    at=[[(k,x) for k,x in enumerate(A) if x>>i&1] for i in range(n)]
    @lru_cache(None)
    def marks(rem):
        if not rem: return (0,)
        t=rem&-rem; ways=list(marks(rem^t))
        for k,x in at[t.bit_length()-1]:
            if x&rem==x: ways.extend((1<<k)|z for z in marks(rem^x))
        return tuple(ways)
    todo=set(marks((1<<n)-1)); marks.cache_clear()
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
for n in range(9): levels.append(sorted({canon(n+1,z) for L in levels[-1] for z in extend(n,L)}))
marked=[]; D=[]; by=defaultdict(list)
for L in levels[9]:
    for child in extend(9,L):
        G=[x^512 for x in child if x&512]; used=sum(G)
        G=tuple(sorted(G+[1<<i for i in range(9) if not used>>i&1]))
        A=tuple(x for x in sec(9,L) if all(x&g!=x for g in G))
        deg=tuple(sum(x>>i&1 for x in A) for i in range(9))
        if max(deg)>7: continue
        i=len(marked); marked.append((G,A)); D.append(deg)
        g=tuple(sorted(x.bit_count() for x in G)); a=tuple(sorted(x.bit_count() for x in A))
        if max(g)<=6 and len(a)>=9: by[g,a].append(i)
profiles=sorted(by)
gm=np.array([[g.count(k) for k in range(10)] for g,a in profiles],dtype=np.int64)
am=np.array([[a.count(k) for k in range(10)] for g,a in profiles],dtype=np.int64)
K=np.array([max(g) for g,a in profiles]); inc=am@np.arange(10)
I,J=np.triu_indices(len(profiles))
keep=(K[I]+K[J]>2)&(inc[I]+inc[J]<=81); I,J=I[keep],J[keep]

def binom(n,k): return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def ext(q): return {tuple(sorted(x.bit_count() for x in sec(q,L))) for L in levels[q]}
@lru_cache(None)
def score(N,m):
    def f(h):
        if h<2: return 0
        if not m: return 3-h
        return 4 if h==2 else 3 if h==3 else 4*(4-h)
    base=4*N if m else 3; F=[f(h) for h in range(N+1)]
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
                base,F=score(N,m); ow=binom(8,r-1)*binom(8,b-1)*F[2]
                def one(s,u):
                    gv=[]; av=[]
                    for k in range(10):
                        v=[binom(k,j)*binom(9-k,s-j) for j in range(k+1)]
                        gv.append(binom(9,u)*sum(v[j]*F[j+z] for j in range(k+1)))
                        av.append(sum(v[j]*(binom(8,u)*F[j]+binom(8,u-1)*F[j+1]) for j in range(k+1))-k*ow)
                    return gm@gv+am@av
                keep=81*ow+one(r,b)[I]+one(b,r)[J]>=base*binom(9,r)*binom(9,b)
                I,J=I[keep],J[keep]

@lru_cache(None)
def fits(sizes,bins):
    if not sizes: return all(used for cap,used in bins)
    if len(sizes)<sum(not used for cap,used in bins): return False
    s=sizes[0]
    for i,(cap,used) in enumerate(bins):
        if cap<s or (i and bins[i]==bins[i-1]): continue
        new=tuple(sorted(bins[:i]+bins[i+1:]+((cap-s,True),)))
        if fits(sizes[1:],new): return True
    return False
sizes=[tuple(sorted((x.bit_count() for x in A),reverse=True)) for G,A in marked]
bins=[tuple(sorted((9-d,False) for d in deg)) for deg in D]
K=[max(g.bit_count() for g in G) for G,A in marked]
pairs=[]
for i,j in zip(I,J):
    P,Q=by[profiles[i]],by[profiles[j]]
    for a,b in (CR(P,2) if i==j else ((a,b) for a in P for b in Q)):
        if fits(sizes[a],bins[b]) and fits(sizes[b],bins[a]):
            if (K[a],-a)<(K[b],-b): a,b=b,a
            pairs.append((a,b))
pairs.sort(key=lambda t:(-K[t[0]],-K[t[1]],t))
digest=lambda pp: sha256(b''.join(u16pair("<HH",*p) for p in pp)).hexdigest()
assert digest(pairs)=="64e3951b022710cc944c2029ebf18bf9b08358a8b255bb4ab0505728f1a5b7d1"

# Exhaustive fixed-support chirotope feasibility, modulo reorientation.
# Each contracted rank-two chirotope must satisfy the three-term GP axiom.
@lru_cache(None)
def tables(n):
    T=list(C(range(n),3)); br={}
    for k,t in enumerate(T,1):
        for a,b,c in permutations(t):
            br[a,b,c]=(1<<k)|((int(a>b)+int(a>c)+int(b>c))&1)
    raw=[(br[a,b,c],br[a,d,e],br[a,b,d],br[a,c,e],br[a,b,e],br[a,c,d])
         for a in range(n) for b,c,d,e in C([i for i in range(n) if i!=a],4)]
    return T,br,raw

def orient(n,L):
    T,br,raw=tables(n); basis={}; zeros=set()
    def insert(x):
        while x>1:
            k=x.bit_length()-1
            if k not in basis: basis[k]=x; return True
            x^=basis[k]
        return not x
    for f in L:
        F=bits[f]; O=bits[((1<<n)-1)^f]
        assert O and len(F)>=3
        zeros.update(br[t].bit_length()-1 for t in C(F,3))
        a,b=F[:2]; j=O[0]
        for c,d in list(C(F,2))[1:]:
            q=br[a,b,j]^br[c,d,j]
            for i in O[1:]:
                if not insert(q^br[a,b,i]^br[c,d,i]): return "parity"
    gauge={}
    for k,t in enumerate(T,1):
        if k in zeros: continue
        v=sum(1<<i for i in t)
        while v:
            h=v.bit_length()-1
            if h not in gauge:
                gauge[h]=v; assert insert(1<<k); break
            v^=gauge[h]
    E=[1]
    for k in range(1,len(T)+1):
        if k not in basis: E.append(1<<k); continue
        x=basis[k]^(1<<k); e=0
        while x:
            t=x&-x; e^=E[t.bit_length()-1]; x^=t
        E.append(e)
    es={v:(None if v.bit_length()-1 in zeros else E[v.bit_length()-1]^(v&1))
        for v in set(br.values())}
    needs=set()
    for r in raw:
        x,y,u,v,s,t=map(es.__getitem__,r)
        terms=[]
        if x is not None and y is not None: terms.append(x^y)
        if u is not None and v is not None: terms.append(1^u^v)
        if s is not None and t is not None: terms.append(s^t)
        if not terms: continue
        if len(terms)==1: return "GP"
        h=terms[0]^terms[1]; j=h if len(terms)==2 else terms[0]^terms[2]
        if h==1 or j==1 or h^j==1: continue
        if not (h or j): return "GP"
        needs.add(tuple(sorted((h,j))))
    nex=len(T); cnf=[]; cache={}
    def lit(x):
        nonlocal nex
        if x&1: return -lit(x^1)
        if x in cache: return cache[x]
        t=x&-x
        if x==t: return t.bit_length()-1
        a,b=lit(t),lit(x^t); nex+=1; q=cache[x]=nex
        cnf.extend(([-a,-b,-q],[a,b,-q],[-a,b,q],[a,-b,q]))
        return q
    for h,j in needs: cnf.append([lit(q) for q in {h,j} if q])
    with Solver(name='g4',bootstrap_with=cnf) as s:
        if not s.solve(): return "GP"
        w=1|sum(1<<v for v in (s.get_model() or []) if 0<v<=len(T))
    assert all((h&w).bit_count()%2 or (j&w).bit_count()%2 for h,j in needs)
    return "feasible"

cnt=Counter()
@lru_cache(None)
def iso_orient(n,L):
    ans=orient(n,L); cnt[n,ans]+=1
    return ans
def checked(n,L):
    return iso_orient(n,canon(n,tuple(sorted(f for f in L if f.bit_count()>=3))))

# Controls: Fano is impossible, non-Fano is real.
fano=(7,25,97,42,82,76,52)
assert all((x&y).bit_count()==1 for x,y in C(fano,2))
assert checked(7,fano)!="feasible" and checked(7,fano[:-1])=="feasible"
freq=Counter(i for p in pairs for i in p)
base={a:tuple(g|512 for g in marked[a][0])+marked[a][1] for a in freq}
status={a:checked(10,base[a]) for a in freq}
live=[(a,b) for a,b in pairs if status[a]==status[b]=="feasible"]
print("Pair universe",len(pairs),"distinct marked types",len(freq),"10-point statuses",Counter(status.values()),
      "surviving pairs",len(live),"survivor digest",digest(live),flush=True)
for a in (4940,4927,4658,5164,1043,5160):
    print("Previously named type",a,status.get(a),marked[a],flush=True)

# For each opposite point its entire owner signature must be feasible on
# the *same* 10-point support with one point added. Do not forbid supersets
# of a failed signature: new zero determinants can change feasibility.
@lru_cache(None)
def forbidden(a,cap):
    G,A=marked[a]
    reject=[]; tried=0
    def visit(h,union,rows):
        nonlocal tried
        for j in range(h,len(A)):
            x=A[j]
            if x&union or (x|union).bit_count()>cap: continue
            rr=rows+(j,); chosen=set(rr)
            flat=tuple(g|512 for g in G)+tuple(y|1024 if k in chosen else y for k,y in enumerate(A))
            tried+=1
            if checked(11,flat)!="feasible": reject.append(rr)
            visit(j+1,x|union,rr)
    visit(0,0,())
    return tuple(reject),tried

def owner_search(a,b):
    G,A=marked[a]; H,B=marked[b]; off=len(A)*9
    U=lambda h,j: 1+9*h+j
    V=lambda h,i: off+1+9*h+i
    clauses=[]; extra=[]
    def amo(xs): clauses.extend([-x,-y] for x,y in C(xs,2))
    for c,opp,Q,fn in ((a,b,A,U),(b,a,B,V)):
        for h in range(len(Q)):
            row=[fn(h,j) for j in range(9)]
            clauses.append(row); amo(row)
        for j in range(9):
            cap=9-D[opp][j]
            rows=[fn(h,j) for h in range(len(Q))]
            clauses.append(rows)
            for h,x in enumerate(Q):
                if x.bit_count()>cap: clauses.append([-rows[h]])
            for rr in forbidden(c,cap)[0]:
                ss=set(rr)
                # With these rows selected, any additional row must avoid
                # their union and fit in the residual capacity.
                mask=sum(Q[h] for h in rr)
                alt=[rows[h] for h,x in enumerate(Q) if h not in ss and not x&mask
                     and x.bit_count()+mask.bit_count()<=cap]
                extra.append([-rows[h] for h in rr]+alt)
    slack=81-sum(D[a])-sum(D[b])
    for i in range(9):
        for j in range(9):
            row=[U(h,j) for h,x in enumerate(A) if x>>i&1]+[V(h,i) for h,x in enumerate(B) if x>>j&1]
            amo(row)
            if not slack or D[a][i]==7 or D[b][j]==7: clauses.append(row)
    with Solver(name='g4',bootstrap_with=clauses) as s:
        s.conf_budget(1800); first=s.solve_limited()
        if first is False: return "owner-UNSAT"
        for cl in extra: s.add_clause(cl)
        s.conf_budget(3500); second=s.solve_limited()
        return "extension-UNSAT" if second is False else "local-feasible" if second else "UNKNOWN"

# Favor reuse of extension tests; this order depends on no feasibility outcome.
use=Counter(i for t in live for i in t)
live.sort(key=lambda t:(-min(use[t[0]],use[t[1]]),-max(use[t[0]],use[t[1]]),t))
results=Counter(); ex={}; done=[]
for a,b in live:
    if monotonic()-start>250: break
    label=owner_search(a,b); results[label]+=1; done.append((a,b))
    ex.setdefault(label,(a,b,marked[a],marked[b]))
    if len(done)%1000==0:
        print("Prefix",len(done),dict(results),"nonisomorphic GP calls",dict(cnt),flush=True)
print("Joint owner tests",len(done),"of",len(live),dict(results),"tested digest",digest(done))
print("Fixed-support GP outcomes by size and reason",dict(cnt))
for tag,data in ex.items(): print("First",tag,data)
print("Seconds",round(monotonic()-start,1))
```
