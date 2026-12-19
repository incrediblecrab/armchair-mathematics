```python
import itertools as it
import time
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Self-contained: no files or imports from previous runs.
start = time.monotonic()
def elapsed():
    return round(time.monotonic() - start, 2)

def canon(E, maps=False):
    n = 1 + max(map(max, E))
    A = [[0]*n for _ in range(n)]
    for u,v in E:
        A[u][v] += 1
        A[v][u] += 1
    best, fs = None, []
    def visit(cells):
        nonlocal best, fs
        while True:
            new = []
            for cell in cells:
                bins = {}
                for v in cell:
                    k = (A[v][v],) + tuple(sum(A[v][w] for w in s) for s in cells)
                    bins.setdefault(k, []).append(v)
                new.extend(bins[k] for k in sorted(bins))
            if len(new) == len(cells):
                break
            cells = new
        choices = [(len(s),i) for i,s in enumerate(cells) if len(s)>1]
        if choices:
            _,i = min(choices)
            for v in cells[i]:
                visit(cells[:i]+[[v],[w for w in cells[i] if w!=v]]+cells[i+1:])
        else:
            f = {s[0]:i for i,s in enumerate(cells)}
            code = tuple(sorted(tuple(sorted((f[u],f[v]))) for u,v in E))
            if best is None or code < best:
                best, fs = code, [f]
            elif maps and code == best:
                fs.append(f)
    visit([list(range(n))])
    return (best,fs) if maps else best

def successors(kernels):
    found = set()
    for E in kernels:
        x = 1 + max(map(max,E))
        y = x+1
        for i,(a,b) in enumerate(E):
            T = E[:i]+E[i+1:]
            found.add(canon(T+((a,x),(x,b),(x,y),(y,y))))
            found.add(canon(T+((a,x),(x,y),(x,y),(y,b))))
            for j in range(i+1,len(E)):
                c,d = E[j]
                T = E[:i]+E[i+1:j]+E[j+1:]
                found.add(canon(T+((a,x),(x,b),(c,y),(y,d),(x,y))))
    return sorted(found)

def generate(limit):
    yield 5, tuple((i,(i+1)%5) for i in range(5)), tuple(range(5))
    kernels = sorted({canon(((0,1),)*3),canon(((0,0),(0,1),(1,1)))})
    for n in range(2,limit-4,2):
        for E in kernels:
            code, aut = canon(E,True)
            assert code == E
            seen = set()
            for extra in it.combinations_with_replacement(range(len(E)),5):
                L = [0]*len(E)
                for i in extra:
                    L[i]+=1
                if any((u==v and L[i]<2) or
                       (i and E[i-1]==E[i] and (L[i]<L[i-1] or L[i]==0))
                       for i,(u,v) in enumerate(E)):
                    continue
                key = tuple((u,v,l) for (u,v),l in zip(E,L))
                if key in seen:
                    continue
                for f in aut:
                    seen.add(tuple(sorted((min(f[u],f[v]),max(f[u],f[v]),l)
                                          for u,v,l in key)))
                h,edges = n,[]
                for (u,v),l in zip(E,L):
                    path = [u]+list(range(h,h+l))+[v]
                    h += l
                    edges.extend(zip(path,path[1:]))
                yield h,tuple(edges),tuple(range(n,h))
        if n+2<=limit-5:
            kernels = successors(kernels)

def adj(n,E):
    A = [[] for _ in range(n)]
    for u,v in E:
        A[u].append(v)
        A[v].append(u)
    return A

perms = list(it.permutations(range(5)))
pairs = list(it.permutations(range(4),2))
pd = {ab:i for i,ab in enumerate(pairs)}
wt = 12**np.arange(5,dtype=np.int32)
digits = (np.arange(12**5,dtype=np.int32)[:,None]//wt)%12
least = np.arange(12**5,dtype=np.int32)
for g in it.permutations(range(4)):
    lut = np.array([pd[g[a],g[b]] for a,b in pairs],dtype=np.int32)
    np.minimum(least,lut[digits]@wt,out=least)
reps = np.unique(least)
orbit = np.searchsorted(reps,least).astype(np.int16)
D = digits[reps]
K = len(D)
assert K == 10376
swap = np.array([pd[b,a] for a,b in pairs],dtype=np.int32)
reverse = np.stack([orbit[swap[D[:,p]]@wt] for p in perms])
allow = np.array([[pd[a,x] for x in range(4) if x not in (a,f)]
                  for a,f in pairs],dtype=np.int32)
expand = np.stack([orbit[allow[D,bits]@wt]
                   for bits in it.product(range(2),repeat=5)],axis=1)
print("four-colour boundary orbits", K, "elapsed", elapsed(), flush=True)

def signature(cap):
    n,E,T = cap
    A = adj(n,E)
    assert sorted(T)==[v for v in range(n) if len(A[v])==2]
    assert all(len(s) in (2,3) and len(set(s))==len(s) and v not in s
               for v,s in enumerate(A))
    order, placed = [],set()
    while len(order)<n:
        v = max(set(range(n))-placed,key=lambda v:
                (sum(w in placed for w in A[v]),len(A[v]),-v))
        order.append(v)
        placed.add(v)
    rank = {v:i for i,v in enumerate(order)}
    before = [[w for w in A[v] if rank[w]<i] for i,v in enumerate(order)]
    close = [[] for _ in order]
    for s in A:
        if len(s)==3:
            close[max(map(rank.get,s))].append(tuple(s))
    c = [-1]*n
    templates = set()
    w5 = wt.tolist()
    def dfs(i,used):
        if i==n:
            t=0
            for j,v in enumerate(T):
                x,y=A[v]
                b,d=c[x],c[y]
                f=b if b==d else 6-c[v]-b-d
                t+=w5[j]*pd[c[v],f]
            templates.add(int(orbit[t]))
            return
        v=order[i]
        banned={c[w] for w in before[i]}
        for h in range(min(used+1,4)):
            if h in banned:
                continue
            c[v]=h
            for x,y,z in close[i]:
                a,b,d=c[x],c[y],c[z]
                if (a==b)+(a==d)+(b==d)!=1:
                    break
            else:
                dfs(i+1,max(used,h+1))
    dfs(0,0)
    S=np.zeros(K,dtype=bool)
    if templates:
        S[expand[list(templates)].ravel()]=True
    return S

# Incremental unrestricted equal-pair selection. A switch activates the
# cross-edge inequality and completes the two affected neighbourhood triples.
def unbounded_solver(L,R):
    n,E,T=L
    m,F,U=R
    N=n+m
    U=tuple(n+v for v in U)
    E=E+tuple((n+a,n+b) for a,b in F)
    A=adj(N,E)
    q={ab:i+1 for i,ab in enumerate(it.combinations(range(N),2))}
    def eq(a,b): return q[min(a,b),max(a,b)]
    C=[[-eq(a,b)] for a,b in E]
    for a,b,c in it.combinations(range(N),3):
        x,y,z=eq(a,b),eq(a,c),eq(b,c)
        C.extend(([-x,-y,z],[-x,y,-z],[x,-y,-z]))
    def triple(a,b,c,guard):
        x,y,z=eq(a,b),eq(a,c),eq(b,c)
        C.extend(guard+cl for cl in ([x,y,z],[-x,-y],[-x,-z],[-y,-z]))
    for s in A:
        if len(s)==3:
            triple(*s,[])
    switches={}
    for i,a in enumerate(T):
        for j,b in enumerate(U):
            h=len(q)+1+5*i+j
            switches[i,j]=h
            C.append([-h,-eq(a,b)])
            triple(*A[a],b,[-h])
            triple(*A[b],a,[-h])
    solver=Solver(name="g4",bootstrap_with=C)
    def test(p):
        if not solver.solve(assumptions=[switches[p[j],j] for j in range(5)]):
            return None
        M=set(solver.get_model())
        c=[min([v]+[w for w in range(v) if eq(w,v) in M]) for v in range(N)]
        J=E+tuple((T[p[j]],U[j]) for j in range(5))
        assert all(c[a]!=c[b] for a,b in J)
        assert all(len({c[w] for w in s})==2 for s in adj(N,J))
        return c,J
    return solver,test

def four_certificate(n,J):
    # Counts of all partial labelled 4-colourings surviving at each depth.
    A=adj(n,J)
    order=[]
    while len(order)<n:
        order.append(max(set(range(n))-set(order),key=lambda v:
                         (sum(w in order for w in A[v]),-v)))
    c=[-1]*n
    profile=[0]*(n+1)
    def rec(i):
        profile[i]+=1
        if i==n:
            return
        v=order[i]
        for h in range(4):
            if any(c[w]==h for w in A[v]):
                continue
            c[v]=h
            if all(-1 in (s:={c[z] for z in A[w]}) or len(s)==2 for w in A[v]):
                rec(i+1)
            c[v]=-1
    rec(0)
    assert profile[-1]==0
    return order,profile

caps=list(generate(11))
nc=Counter(c[0] for c in caps)
print("cap census", sorted(nc.items()), "elapsed", elapsed(), flush=True)
assert nc=={5:1,7:6,9:52,11:536}
sigs=[]
for n in sorted(nc):
    group=[c for c in caps if c[0]==n]
    sigs.extend(signature(c) for c in group)
    sizes=sorted(int(s.sum()) for s in sigs[-len(group):])
    print("order/empty/min/median/max",n,sizes.count(0),sizes[0],
          sizes[len(sizes)//2],sizes[-1],"elapsed",elapsed(),flush=True)
for state,ok in zip(D,sigs[0]):
    a,b=zip(*(pairs[d] for d in state))
    assert bool(ok)==all(a[i]!=a[(i+1)%5] and
                         len({a[i-1],a[(i+1)%5],b[i]})==2 for i in range(5))

def search():
    # Keep census IDs. All 120 relative matchings per unordered pair, including self-pairs.
    seq=sorted((i for i,s in enumerate(sigs) if s.any()),
               key=lambda i:(caps[i][0],int(sigs[i].sum()),i))
    inds={i:np.flatnonzero(sigs[i]).tolist() for i in seq}
    tested,missing,badpairs=Counter(),Counter(),Counter()
    for base in range(0,len(seq),12):
        ids=seq[base:base+12]
        P=np.concatenate([np.packbits(sigs[j][reverse],axis=0,bitorder="little").T
                          for j in ids],axis=1)
        posts=[int.from_bytes(row.tobytes(),"little") for row in P]
        full=(1<<(120*len(ids)))-1
        for r,i in enumerate(seq[:base+len(ids)]):
            lo=max(0,r-base)
            mask=full^((1<<(120*lo))-1)
            for j in ids[lo:]:
                tested[caps[i][0],caps[j][0]]+=120
            for t in inds[i]:
                mask &= ~posts[t]
                if not mask:
                    break
            while mask:
                b=((mask&-mask).bit_length()-1)//120
                val=(mask>>(120*b))&((1<<120)-1)
                mask^=val<<(120*b)
                j=ids[b]
                key=caps[i][0],caps[j][0]
                missing[key]+=val.bit_count()
                badpairs[key]+=1
                solver,test=unbounded_solver(caps[i],caps[j])
                try:
                    while val:
                        bit=val&-val
                        val-=bit
                        p=perms[bit.bit_length()-1]
                        result=test(p)
                        if result is not None:
                            c,J=result
                            print("HIT: census IDs",i,j,"caps (n, edges, terminals)",
                                  caps[i],caps[j],"right->left matching",p,
                                  "colouring left then right",c,flush=True)
                            print("independent four-colour order/profile",
                                  four_certificate(len(c),J),flush=True)
                            return
                finally:
                    solver.delete()
        if base%120==0 or base+12>=len(seq):
            print("processed partners",min(base+12,len(seq)),"tested",sum(tested.values()),
                  "four-UNSAT, all unrestricted-UNSAT",sum(missing.values()),
                  "elapsed",elapsed(),flush=True)
    for k in sorted(tested):
        print("orders / matchings / four-UNSAT / pairs with a miss",
              k,tested[k],missing[k],badpairs[k])
    assert sum(tested.values())==120*len(seq)*(len(seq)+1)//2
    assert missing[5,9]==20
    print("COMPLETE; unrestricted-feasible four-UNSAT joins: 0",flush=True)
search()
```
