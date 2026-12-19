```python
import tempfile, pathlib, os
work = pathlib.Path(tempfile.mkdtemp(prefix="five_caps_"))
os.chdir(work)
print("workspace", work, flush=True)
src = r'''
import itertools as it
from collections import Counter
import numpy as np
from pysat.solvers import Solver

def canonical(E, all_maps=False):
    n = 1 + max(max(e) for e in E)
    A = [[0]*n for _ in range(n)]
    for u,v in E:
        A[u][v] += 1
        A[v][u] += 1
    best, maps = None, []
    def visit(cells):
        nonlocal best, maps
        while True:
            out = []
            for cell in cells:
                bins = {}
                for v in cell:
                    key = (A[v][v],) + tuple(sum(A[v][w] for w in s) for s in cells)
                    bins.setdefault(key, []).append(v)
                out.extend(bins[k] for k in sorted(bins))
            if len(out) == len(cells): break
            cells = out
        choices = [(len(s),i) for i,s in enumerate(cells) if len(s)>1]
        if choices:
            _,i = min(choices)
            for v in cells[i]:
                visit(cells[:i]+[[v],[w for w in cells[i] if w!=v]]+cells[i+1:])
        else:
            f = {s[0]:i for i,s in enumerate(cells)}
            code = tuple(sorted(tuple(sorted((f[u],f[v]))) for u,v in E))
            if best is None or code < best:
                best, maps = code,[f]
            elif all_maps and code == best: maps.append(f)
    visit([list(range(n))])
    return (best,maps) if all_maps else best

def next_kernels(kernels):
    found = set()
    for E in kernels:
        x = 1+max(max(e) for e in E)
        y = x+1
        for i,(a,b) in enumerate(E):
            T = E[:i]+E[i+1:]
            found.add(canonical(T+((a,x),(x,b),(x,y),(y,y))))
            found.add(canonical(T+((a,x),(x,y),(x,y),(y,b))))
            for j in range(i+1,len(E)):
                c,d = E[j]
                T = E[:i]+E[i+1:j]+E[j+1:]
                found.add(canonical(T+((a,x),(x,b),(c,y),(y,d),(x,y))))
    return sorted(found)

def make_caps(limit):
    yield (5,tuple((i,(i+1)%5) for i in range(5)),tuple(range(5)))
    kernels = sorted({canonical(((0,1),)*3),canonical(((0,0),(0,1),(1,1)))})
    for n in range(2,limit-4,2):
        for E in kernels:
            code,aut = canonical(E, True)
            assert code == E
            seen = set()
            for extra in it.combinations_with_replacement(range(len(E)),5):
                L = [0]*len(E)
                for i in extra: L[i]+=1
                if any((u==v and L[i]<2) or
                       (i and E[i-1]==E[i] and (L[i]<L[i-1] or L[i]==0))
                       for i,(u,v) in enumerate(E)): continue
                key = tuple((u,v,l) for (u,v),l in zip(E,L))
                if key in seen: continue
                for f in aut:
                    seen.add(tuple(sorted((min(f[u],f[v]),max(f[u],f[v]),l) for u,v,l in key)))
                h,edges = n,[]
                for (u,v),l in zip(E,L):
                    path = [u]+list(range(h,h+l))+[v]
                    h+=l
                    edges.extend(zip(path,path[1:]))
                yield h,tuple(edges),tuple(range(n,h))
        if n+2<=limit-5: kernels = next_kernels(kernels)

def adj(n,E):
    A = [[] for _ in range(n)]
    for u,v in E: A[u].append(v); A[v].append(u)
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
# Right terminal j is joined to left terminal p[j].
reverse = np.stack([orbit[swap[D[:,p]]@wt] for p in perms])
allow = np.array([[pd[a,x] for x in range(4) if x not in (a,f)] for a,f in pairs],dtype=np.int32)
expand = np.stack([orbit[allow[D,bits]@wt] for bits in it.product(range(2),repeat=5)],axis=1)

def signature(cap):
    n,E,T = cap
    A = adj(n,E)
    order = []
    left = set(range(n))
    while left:
        v = max(left,key=lambda v:(sum(w not in left for w in A[v]),len(A[v]),-v))
        order.append(v); left.remove(v)
    c = [-1]*n
    local = [[A[w] for w in A[v] if len(A[w])==3] for v in range(n)]
    pow12 = wt.tolist()
    templates = set()
    def dfs(i,used):
        if i==n:
            t=0
            for j,v in enumerate(T):
                b,d = (c[w] for w in A[v])
                f = b if b==d else 6-c[v]-b-d
                t += pow12[j]*pd[c[v],f]
            templates.add(int(orbit[t]))
            return
        v=order[i]
        banned={c[w] for w in A[v]}
        for h in range(min(used+1,4)):
            if h in banned: continue
            c[v]=h
            for x,y,z in local[v]:
                a,b,d=c[x],c[y],c[z]
                if min(a,b,d)>=0 and not ((a==b)+(a==d)+(b==d)==1): break
            else: dfs(i+1,max(used,h+1))
        c[v]=-1
    dfs(0,0)
    S=np.zeros(K,dtype=bool)
    if templates: S[expand[list(templates)].ravel()]=True
    return S

def join(A,B,p):
    n,E,T=A; m,F,U=B
    return n+m,E+tuple((n+a,n+b) for a,b in F)+tuple((T[p[j]],n+U[j]) for j in range(5))

def unrestricted(n,E):
    # Equalities are an equivalence relation. Each neighbourhood selects exactly one equal pair.
    q={ab:i+1 for i,ab in enumerate(it.combinations(range(n),2))}
    def eq(a,b): return q[min(a,b),max(a,b)]
    C=[[-eq(a,b)] for a,b in E]
    for a,b,c in it.combinations(range(n),3):
        x,y,z=eq(a,b),eq(a,c),eq(b,c)
        C.extend(([-x,-y,z],[-x,y,-z],[x,-y,-z]))
    for a,b,c in adj(n,E):
        x,y,z=eq(a,b),eq(a,c),eq(b,c)
        C.extend(([x,y,z],[-x,-y],[-x,-z],[-y,-z]))
    with Solver(name='g4',bootstrap_with=C) as s:
        if not s.solve(): return None
        M=set(s.get_model())
    c=[min([i]+[j for j in range(i) if eq(i,j) in M]) for i in range(n)]
    assert all(c[a]!=c[b] for a,b in E)
    assert all(len({c[w] for w in row})==2 for row in adj(n,E))
    return c

def search(caps,sigs):
    seq=sorted((i for i,s in enumerate(sigs) if s.any()),key=lambda i:(sigs[i].sum(),i))
    caps=[caps[i] for i in seq]; sigs=[sigs[i] for i in seq]
    inds=[np.flatnonzero(s).tolist() for s in sigs]
    tested,missing=Counter(),Counter()
    for base in range(0,len(caps),24):
        B=sigs[base:base+24]
        # Bit (120*b+k) is partner b with matching perms[k].
        P=np.concatenate([np.packbits(s[reverse],axis=0,bitorder='little').T for s in B],axis=1)
        posts=[int.from_bytes(row.tobytes(),'little') for row in P]
        full=(1<<(120*len(B)))-1
        for i in range(base+len(B)):
            start=max(0,i-base)
            mask=full ^ ((1<<(120*start))-1)
            for j in range(start,len(B)):
                tested[tuple(sorted((caps[i][0],caps[base+j][0])))]+=120
            for t in inds[i]:
                mask &= ~posts[t]
                if not mask: break
            while mask:
                bit=mask & -mask; mask-=bit
                b,k=divmod(bit.bit_length()-1,120); j=base+b
                missing[tuple(sorted((caps[i][0],caps[j][0])))]+=1
                n,E=join(caps[i],caps[j],perms[k])
                c=unrestricted(n,E)
                if c is not None:
                    print("HIT",caps[i],caps[j],"right->left",perms[k],"colours",c,
                          "signature sizes",len(inds[i]),len(inds[j]),flush=True)
                    return
    print("order pair / matchings / four-UNSAT (= unrestricted-UNSAT)")
    for k in sorted(tested): print(k,tested[k],missing[k])
    print("total",sum(tested.values()),sum(missing.values()),flush=True)
'''
pathlib.Path("capsearch.py").write_text(src)
from capsearch import *
import pickle
caps=list(make_caps(9))
assert Counter(x[0] for x in caps)=={5:1,7:6,9:52}
sigs=[signature(x) for x in caps]
for n in (5,7,9):
    sizes=[int(s.sum()) for cap,s in zip(caps,sigs) if cap[0]==n]
    print("order, cap count, min/max boundary orbits",n,len(sizes),min(sizes),max(sizes))
# Direct check on every pentagon state, independent of the template enumerator.
for digits5,ok in zip(D,sigs[0]):
    a,b=zip(*(pairs[d] for d in digits5))
    assert bool(ok)==all(a[i]!=a[(i+1)%5] and len({a[i-1],a[(i+1)%5],b[i]})==2 for i in range(5))
with open("through9.pkl","wb") as f: pickle.dump((caps,sigs),f)
search(caps,sigs)
```
