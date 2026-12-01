```python
from collections import Counter
from functools import lru_cache, reduce
from itertools import product
from math import comb, gcd, prod
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()

def graph(n, kind):
    if kind == "prism":
        h = n // 2
        es = [(s+i, s+(i+1)%h) for s in (0,h) for i in range(h)]
        es += [(i,h+i) for i in range(h)]
    else:
        es = [(i,(i+1)%n) for i in range(n)]
        es += [(0,2),(1,n//2),(2,n-2),(0,n//2+1)]
    return sorted({tuple(sorted(e)) for e in es})

def primitive(v):
    while v and not v[-1]:
        v.pop()
    if not v:
        return v
    g = reduce(gcd,v)
    return [x//abs(g) for x in v]

def sturm(row):
    P = primitive(list(map(int,row)))
    seq = [P,primitive([i*P[i] for i in range(1,len(P))])]
    while seq[-1]:
        a,b = seq[-2][:],seq[-1]
        while len(a) >= len(b):
            shift = len(a)-len(b)
            c = a[-1] if b[-1]>0 else -a[-1]
            a = [abs(b[-1])*x for x in a]
            for i,y in enumerate(b):
                a[shift+i] -= c*y
            a = primitive(a)
        seq.append([-x for x in a])
    seq.pop()
    if len(seq[-1]) > 1:
        Q = sp.Poly.from_list(P[::-1],sp.Symbol("t")).sqf_part()
        return sturm(Q.all_coeffs()[::-1])
    def var(v):
        s = [a>0 for a in v if a]
        return sum(x!=y for x,y in zip(s,s[1:]))
    return len(P)-1,var([s[-1]*(-1)**(len(s)-1) for s in seq]),var([s[0] for s in seq])

@lru_cache(None)
def kernel(r,s,dual):
    gap = r-s
    i = gap-int(dual)
    assert gap > 0
    M = np.zeros((s//2+1,(r-int(dual))//2+1),dtype=np.int64)
    for j in range(i//2+1):
        for a in range(M.shape[0]):
            M[a,a+j] = (-1)**(gap+1+j)*comb(i-j,j)
    return M

class Engine:
    def __init__(self,n,kind):
        self.n,self.E,self.top = n,graph(n,kind),(1<<n)-1
        E,q = self.E,len(self.E)
        adj = [[] for _ in range(n)]
        for i,(a,b) in enumerate(E):
            adj[a].append((b,i))
            adj[b].append((a,i))
        # Delete exactly the edge masks containing a simple cycle.
        ok = np.ones((2,)*q,dtype=bool)
        def walk(v,path,ids):
            for w,i in adj[v]:
                if w == path[0] and len(path)>=3 and path[1]<v:
                    S = set(ids+[i])
                    ok[tuple(1 if e in S else slice(None) for e in range(q))] = False
                elif w > path[0] and w not in path:
                    walk(w,path+[w],ids+[i])
        for v in range(n):
            walk(v,[v],[])
        self.I,self.tree,self.mf,self.fdata,self.pos,self.sub = [],[],[],[],[],[]
        pops = np.array([0],dtype=np.uint8)
        for _ in E:
            pops = np.concatenate((pops,pops+1))
        for u in range(1<<n):
            I = tuple(i for i,(a,b) in enumerate(E) if u>>a&1 and u>>b&1)
            self.I.append(I)
            blocks = [1<<i for i in range(n) if u>>i&1]
            for i in I:
                a,b = E[i]
                A = next(x for x in blocks if x>>a&1)
                B = next(x for x in blocks if x>>b&1)
                if A != B:
                    blocks.remove(A); blocks.remove(B); blocks.append(A|B)
            possible = all(c.bit_count()>1 for c in blocks)
            self.pos.append(possible)
            tc = []
            for c in blocks:
                J = tuple(i for i in I if c>>E[i][0]&1)
                if len(J) == c.bit_count()-1:
                    tc.append(J)
            self.tree.append(tc)
            self.mf.append(u.bit_count()-len(blocks))
            sl = tuple(slice(None) if i in I else 0 for i in range(q))
            good = np.flatnonzero(ok[sl])
            self.fdata.append((good,pops[good]))
            subs = []
            if possible and u:
                w = (u-1)&u
                while True:
                    if self.pos[w]:
                        subs.append((w,u^w))
                    if not w:
                        break
                    w = (w-1)&u
            self.sub.append(subs)

    def evaluate(self,ops,dtype):
        # A positive axis operation evaluates at that multiplicity;
        # 0 takes the difference eval(3)-eval(2), always the final operation.
        top = self.top
        axes = [tuple(i for i in I if len(ops[i])>1) for I in self.I]
        shp = [tuple(len(ops[i]) for i in iu) for iu in axes]
        lens = [prod(s) for s in shp]
        marked = {i for i,op in enumerate(ops) if op==(0,)}
        req = [marked.intersection(I) for I in self.I]
        fc = {}
        def forests(u):
            if u in fc:
                return fc[u]
            I,L = self.I[u],self.mf[u]+1
            g,j = self.fdata[u]
            raw = np.zeros((1<<len(I),L),dtype=dtype)
            raw[g,j] = 1
            f = raw.reshape((2,)*len(I)+(L,))
            # Eliminate constant axes before expanding variable ones.
            live = list(I)
            for i in [i for i in I if len(ops[i])==1]+list(axes[u]):
                ax = live.index(i)
                v = np.moveaxis(f,ax,0)
                def apply(m):
                    return v[1] if m==0 else v[0]+m*v[1]
                if len(ops[i])==1:
                    f = apply(ops[i][0])
                    live.pop(ax)
                else:
                    f = np.moveaxis(np.stack([apply(m) for m in ops[i]]),0,ax)
            fc[u] = f.reshape(-1,L)
            return fc[u]

        A = [None]*(top+1)
        for u in range(top+1):
            if not self.pos[u]:
                continue
            iu = axes[u]
            invalid = []
            for J in self.tree[u]:
                if all(1 in ops[i] for i in J):
                    invalid.append(tuple(i for i in J if i in iu))
            if () in invalid:
                continue
            dual,a = u==top,u.bit_count()
            split = []
            for w,D in self.sub[u]:
                if A[w] is None or req[u]-req[w]-req[D]:
                    continue
                order = axes[D]+axes[w]
                perm = tuple(order.index(i) for i in iu if i in order)+(len(order),)
                sl = tuple(slice(None) if i in order else slice(0,len(ops[i])-int(0 in ops[i]))
                           for i in iu)
                shape = tuple(len(ops[i]) if i in order else 1 for i in iu)
                split.append((w,D,forests(D),perm,sl,shape))
            outlist = []
            for k in range(self.mf[top^u]+1):
                r = a+k
                L = (r-int(dual))//2+1
                out = np.zeros(shp[u]+(L,),dtype=dtype)
                if r==0:
                    out[0] = 1
                for j in range(k):
                    out += comb(k,j)*(outlist[j] @ kernel(r,a+j,dual))
                for w,D,f,perm,sl,shape in split:
                    b = w.bit_count()
                    B = np.empty((f.shape[1],lens[w],L),dtype=dtype)
                    for e in range(f.shape[1]):
                        Z = A[w][e].reshape(lens[w],-1) @ kernel(r,b+e,dual)
                        for j in range(1,k+1):
                            Z += comb(k,j)*(A[w][e+j].reshape(lens[w],-1) @ kernel(r,b+e+j,dual))
                        B[e] = Z
                    v = (f @ B.reshape(f.shape[1],-1)).reshape(shp[D]+shp[w]+(L,))
                    out[sl] += v.transpose(perm).reshape(shape+(L,))
                for J in invalid:
                    out[tuple(ops[i].index(1) if i in J else slice(None) for i in iu)] = 0
                outlist.append(out)
            A[u] = outlist
        return A[top][0]

seps = {11:[(-3,1),(-1,2),(-1,14),(-1,64)],
        12:[(-1,1),(-1,4),(-1,16),(-1,128)],
        13:[(-5,1),(-1,2),(-1,7),(-1,32),(-1,256)],
        14:[(-1,1),(-1,3),(-1,8),(-1,32),(-1,256)]}

def run(n,kind,full):
    en = Engine(n,kind)
    E,q,d = en.E,len(en.E),(n-1)//2
    if full:
        free = list(range(q))
        back = [1]*q
    else:
        # Keep eight independently unbounded edges, concentrated on overlapping
        # lines, against an explicitly mixed weak/strong background.
        free = sorted(sorted(range(q),key=lambda i:(min(E[i]),-max(E[i]),i))[:8])
        back = [1+int(i%3==1) for i in range(q)]
    boundops = tuple((3,) if i in free else (back[i],) for i in range(q))
    upper = tuple(map(int,en.evaluate(boundops,object)))
    # Gamma is coefficientwise monotone under adding copies by Thm 6.6:
    # these bicircular matroids are simple, rank is unchanged, and the extra
    # terms have nonnegative gamma. Bound each alternating mixed difference.
    bound = max(upper)*(1<<len(free))
    dtype = np.int64 if bound < 1<<63 else object
    print("START",n,kind,"free",free,"bound",bound,"arithmetic",dtype.__name__,flush=True)
    split = free[:-12] if len(free)>12 else []
    rest = [i for i in free if i not in split]
    forms = [(1,0,1)]+[(a,b,(-1)**(d-j)) for j,(a,b) in enumerate(seps[n],1)]+[(0,1,1)]
    minima = [None]*len(forms)
    basemin = [None]*len(forms)
    neg = [0]*len(forms)
    nz = 0
    census = Counter()
    # This is the rank-11 edge vector actually printed by run 1.
    first11 = [1,2,2,2,2,1,1,2,2,1,1,2,1,2,2]
    firstG = (84627,86590850,3902005005,28109629947,37357253472,4698965203)
    checked = False
    for ds in product((1,2,0),repeat=len(split)):
        ops = [(back[i],) for i in range(q)]
        for i in rest:
            ops[i] = (1,2,0)
        for i,z in zip(split,ds):
            ops[i] = (z,)
        tensor = en.evaluate(ops,dtype)
        rows = tensor.reshape(-1,d+1)
        use = np.any(rows!=0,axis=1)
        nz += int(use.sum())
        base = None
        if 0 not in ds:
            base = tensor[(slice(0,2),)*len(rest)].reshape(-1,d+1)
            for k,row in enumerate(base):
                s = sturm(row)
                census[s] += 1
                if s[1]-s[2] != s[0]:
                    m = back[:]
                    for i,z in zip(split,ds):
                        m[i] = z
                    for i,z in zip(rest,np.unravel_index(k,(2,)*len(rest))):
                        m[i] = 1+int(z)
                    print("DEFICIT",n,E,m,tuple(map(int,row)),s,flush=True)
                    return False
        if full and ds == tuple(first11[i] for i in split):
            got = tuple(map(int,tensor[tuple(first11[i]-1 for i in rest)]))
            print("corrected rank-11 sample",got,"expected",firstG,flush=True)
            assert got == firstG
            checked = True
        mx = list(map(int,np.max(np.abs(rows),axis=0)))
        for j,(a,b,sgn) in enumerate(forms):
            weights = [sgn*a**i*b**(d-i) for i in range(d+1)]
            dt = object if dtype is object or sum(abs(v)*z for v,z in zip(weights,mx))>=1<<63 else np.int64
            weights = np.array(weights,dtype=dt)
            vals = rows @ weights
            if use.any():
                v = int(vals[use].min())
                minima[j] = v if minima[j] is None else min(minima[j],v)
            neg[j] += int(np.count_nonzero(vals<0))
            if base is not None:
                v = int((base @ weights).min())
                basemin[j] = v if basemin[j] is None else min(basemin[j],v)
    assert (not full or checked) and sum(census.values())==1<<len(free)
    print("RESULT",n,kind,"edges",E,"free",free,"background",back,
          "binary Sturm",dict(census),"nonzero/total",(nz,3**len(free)),
          "forms",forms,"nonzero minima",minima,"base minima",basemin,"negative terms",neg,
          "unbounded certificate",not any(neg) and min(basemin)>0,
          "seconds",round(monotonic()-start,2),flush=True)
    return True

for n,kind,full in [(11,"chord",True),(12,"prism",False),(13,"chord",False),
                    (14,"prism",False),(12,"chord",False),(14,"chord",False)]:
    if monotonic()-start>210 or not run(n,kind,full):
        break
```
