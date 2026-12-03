```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from time import monotonic
from hashlib import sha256
from struct import pack
import base64, zlib
import numpy as np
from pysat.solvers import Solver

start = monotonic()
bits = [tuple(i for i in range(10) if x >> i & 1) for x in range(1024)]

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
    for x in L: pairs.difference_update((1<<i)|(1<<j) for i,j in C(bits[x],2))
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
            a=stack.pop(); v=[]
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
def score(N):
    f=lambda h: 3-h if h>=2 else 0
    F=[f(h) for h in range(N+1)]
    for h in range(2,N+1):
        if 2*h<=N+1: continue
        q=N-h
        lb=f(h)+h*q+min(sum(min(f(j),f(j+1)-j) for j in a) for a in ext(q))
        F[h]+=3-(max(3,lb) if h<N else lb)
    return F+[0]*12
for r in range(9,-1,-1):
    for b in range(9,-1,-1):
        for z in (0,1):
            N=r+b+z
            if N<3: continue
            F=score(N); ow=binom(8,r-1)*binom(8,b-1)*F[2]
            def one(s,u):
                gv=[]; av=[]
                for k in range(10):
                    v=[binom(k,j)*binom(9-k,s-j) for j in range(k+1)]
                    gv.append(binom(9,u)*sum(v[j]*F[j+z] for j in range(k+1)))
                    av.append(sum(v[j]*(binom(8,u)*F[j]+binom(8,u-1)*F[j+1]) for j in range(k+1))-k*ow)
                return gm@gv+am@av
            keep=81*ow+one(r,b)[I]+one(b,r)[J]>=3*binom(9,r)*binom(9,b)
            I,J=I[keep],J[keep]

@lru_cache(None)
def fits(sizes,bins):
    if not sizes: return all(used for cap,used in bins)
    if len(sizes)<sum(not used for cap,used in bins): return False
    s=sizes[0]
    for i,(cap,used) in enumerate(bins):
        if cap<s or (i and bins[i]==bins[i-1]): continue
        if fits(sizes[1:],tuple(sorted(bins[:i]+bins[i+1:]+((cap-s,True),)))): return True
    return False
sizes=[tuple(sorted((x.bit_count() for x in A),reverse=True)) for G,A in marked]
bins=[tuple(sorted((9-d,False) for d in deg)) for deg in D]
K=[max(g.bit_count() for g in G) for G,A in marked]
pairs=[]
for i,j in zip(I,J):
    P,Q=by[profiles[i]],by[profiles[j]]
    for a,b in (CR(P,2) if i==j else product(P,Q)):
        if fits(sizes[a],bins[b]) and fits(sizes[b],bins[a]):
            if (K[a],-a)<(K[b],-b): a,b=b,a
            pairs.append((a,b))
pairs.sort(key=lambda t:(-K[t[0]],-K[t[1]],t))
def digest(pp): return sha256(b''.join(pack("<HH",*p) for p in pp)).hexdigest()
assert digest(pairs)=="64e3951b022710cc944c2029ebf18bf9b08358a8b255bb4ab0505728f1a5b7d1"

@lru_cache(None)
def autos(G,A):
    cells=defaultdict(list)
    for i in range(9):
        cells[next(g.bit_count() for g in G if g>>i&1),
              tuple(sorted(a.bit_count() for a in A if a>>i&1))].append(i)
    cells=list(cells.values()); ans=[]; S=set(G); T=set(A)
    for pp in product(*(permutations(c) for c in cells)):
        g=list(range(9))
        for c,q in zip(cells,pp):
            for i,j in zip(c,q): g[i]=j
        def image(x): return sum(1<<g[i] for i in bits[x])
        if all(image(x) in S for x in G) and all(image(x) in T for x in A): ans.append(tuple(g))
    return ans

class Joint:
    def __init__(self,a,b=None,owners_only=False):
        self.n=1; f=self.f=[[1]]
        def var():
            self.n+=1; return self.n
        def clause(*xs):
            if 1 not in xs:
                f.append([x for x in xs if x!=-1] if -1 in xs else xs)
        def eq(u,v,h):
            clause(h,-u,v); clause(h,u,-v)
        def total(nn):
            o={}
            for i,j in C(range(nn),2):
                v=var(); o[i,j]=v; o[j,i]=-v
            for i,j,k in C(range(nn),3):
                f.extend(((-o[i,j],-o[j,k],o[i,k]),(o[i,j],o[j,k],-o[i,k])))
            return o
        data=[marked[a]] if b is None else [marked[a],marked[b]]
        N=9*len(data)
        groups=[tuple(i+9*c for i in bits[g]) for c,(G,A) in enumerate(data) for g in G]
        gi={i:h for h,q in enumerate(groups) for i in q}
        pl={}; ow={}
        for c,(G,A) in enumerate(data):
            for h,x in enumerate(A):
                for i,j in C(bits[x],2):
                    i+=9*c; j+=9*c; pl[i,j]=pl[j,i]=(c,h)
                if b is None: continue
                row=[]
                for j0 in range(9):
                    j=j0+9*(1-c); v=ow[c,h,j]=var(); row.append(v)
                    if x.bit_count()+D[(a,b)[1-c]][j0]>9: f.append((-v,))
                f.append(row); f.extend((-u,-v) for u,v in C(row,2))
            if b is not None:
                for j in range(9*(1-c),9*(1-c)+9):
                    f.append([ow[c,h,j] for h in range(len(A))])
        if b is not None:
            slack=81-sum(D[a])-sum(D[b])
            for i in range(9):
                for j in range(9):
                    q=[ow[0,h,j+9] for h,x in enumerate(data[0][1]) if x>>i&1]
                    q.extend(ow[1,h,i] for h,x in enumerate(data[1][1]) if x>>j&1)
                    f.extend((-v,-w) for v,w in C(q,2))
                    if not slack or D[a][i]==7 or D[b][j]==7: f.append(q)
        if owners_only: return
        X=total(len(groups)); Y={}
        for q in groups:
            for (i,j),v in total(len(q)).items(): Y[q[i],q[j]]=v
        cut=max(range(len(data[0][0])),key=lambda h:len(groups[h]))
        for h in range(len(groups)):
            if h!=cut: f.append((X[cut,h],))
        for c,(G,A) in enumerate(data):
            gg=autos(G,A)
            if c==0: gg=[g for g in gg if all(g[i] in groups[cut] for i in groups[cut])]
            for ii in range(9):
                i=ii+9*c
                for jj in {g[ii] for g in gg}-{ii}:
                    j=jj+9*c
                    f.append((Y[i,j] if gi[i]==gi[j] else X[gi[i],gi[j]],))
                gg=[g for g in gg if g[ii]==ii]
        def tie(i,j,k):
            if i//9==j//9==k//9:
                return 1 if pl.get((i,j)) is not None and pl[i,j]==pl.get((i,k)) else -1
            r,s,t=next((r,s,t) for r,s,t in ((i,j,k),(i,k,j),(j,k,i)) if r//9==s//9)
            h=pl.get((r,s))
            return -1 if h is None else ow[*h,t]
        tau={}
        for i in range(N):
            groups2=defaultdict(list)
            for j in range(N):
                if gi[j]!=gi[i]: groups2[pl[i,j] if i//9==j//9 else j].append(j)
            lists=list(groups2.values()); O={}
            for h,k in C(range(len(lists)),2):
                t=tie(i,lists[h][0],lists[k][0]); u=var()
                if t==-1: v=-u
                else:
                    v=var()
                    clause(-u,-v); clause(-u,-t); clause(-v,-t); clause(u,v,t)
                O[h,k]=u; O[k,h]=v
            for h,k,l in C(range(len(lists)),3):
                x,y,z=O[h,k],O[k,l],O[l,h]
                xx,yy,zz=O[k,h],O[l,k],O[h,l]
                if (xx,yy,zz)==(-x,-y,-z):
                    f.extend(((x,y,z),(-x,-y,-z)))
                else:
                    f.extend(((x,y,-zz),(y,z,-xx),(z,x,-yy),
                              (xx,zz,-y),(zz,yy,-x),(yy,xx,-z)))
            for h,qs in enumerate(lists):
                for k,rs in enumerate(lists):
                    v=-1 if k==h else O[h,k]
                    for j in qs:
                        for l in rs: tau[i,j,l]=v
        cache={}
        def link(i,j,k):
            u,v=sorted((gi[i],gi[j])); w=gi[k]; key=(u,v,w)
            t=cache.get(key)
            if t is None:
                t=cache[key]=var(); x=X[u,w]; y=X[v,w]
                eq(t,y,x); eq(t,-y,-x)
            eq(tau[i,j,k],tau[j,i,k],t); eq(tau[i,j,k],tau[j,k,i],-t)
        for i,j,k in C(range(N),3):
            if gi[i]==gi[j]==gi[k]: continue
            if gi[i]!=gi[j] and gi[i]!=gi[k] and gi[j]!=gi[k]:
                link(i,j,k); link(j,k,i)
            else:
                u,v,w=next((u,v,w) for u,v,w in ((i,j,k),(i,k,j),(j,k,i)) if gi[u]==gi[v])
                x=X[gi[w],gi[u]]; y=Y[u,v]
                eq(tau[w,u,v],y,-x); eq(tau[w,u,v],-y,x)

def solve(ins,budget=None):
    with Solver(name='g4',bootstrap_with=ins.f) as s:
        if budget is None: return s.solve()
        s.conf_budget(budget)
        return s.solve_limited()

possible={a:solve(Joint(a)) for a in sorted({i for p in pairs for i in p})}
live=[(a,b) for a,b in pairs if possible[a] and possible[b]]
assert digest(live)=="39764b8538ece7c956831f640536d9d7497fc77251a4cd7929dbbd1951fd99db"
live=[(a,b) for a,b in live if solve(Joint(a,b,True))]
assert len(live)==1786
print("1786 independently reproduced. Largest p-pencil sizes:",
      sorted(Counter(K[a] for a,b in live).items()),"elapsed",round(monotonic()-start,1),flush=True)

# First full joint pass, with a bounded conflict count. Save *all* non-exclusions
# in transportable shards, so fresh interpreters need not replay enumeration.
stat=Counter(); remaining=[]; excluded=[]; feasible=[]
for i,(a,b) in enumerate(sorted(live,key=lambda t:(K[t[0]],t))):
    if monotonic()-start>235:
        remaining.append((a,b)); stat[K[a],"untried"]+=1; continue
    ans=solve(Joint(a,b),1200)
    if ans is False: excluded.append((a,b)); stat[K[a],"UNSAT"]+=1
    else:
        remaining.append((a,b)); stat[K[a],"SAT" if ans else "budget"]+=1
        if ans: feasible.append((a,b))
    if (i+1)%500==0: print("Processed",i+1,dict(stat),flush=True)
print("Joint results",sorted(stat.items()),"exclusions",len(excluded),
      "digest",digest(sorted(excluded)),"SAT candidates",feasible,flush=True)

# Shard format: zlib -> little-endian uint16 words.
# ntypes; per type: original ID, len(non-singleton p-groups), those masks,
# len(off-p lines of size >=3), those masks; then pairs of zero-based local
# type indices until EOF. Singletons and ordinary lines follow by completion.
for k in range(2,7):
    arr=[(a,b) for a,b in remaining if K[a]==k]
    if not arr: continue
    ids=sorted({i for p in arr for i in p}); idx={i:j for j,i in enumerate(ids)}
    words=[len(ids)]
    for i in ids:
        G,A=marked[i]
        g=[x for x in G if x.bit_count()>1]; l=[x for x in A if x.bit_count()>2]
        words.extend([i,len(g),*g,len(l),*l])
    for a,b in arr: words.extend((idx[a],idx[b]))
    raw=pack('<'+'H'*len(words),*words)
    print("SHARD",k,"pairs",len(arr),"types",len(ids),"sha256",sha256(raw).hexdigest(),
          base64.b85encode(zlib.compress(raw,9)).decode(),flush=True)
print("Seconds",round(monotonic()-start,1))
```
