```python
from itertools import permutations, product
from functools import reduce
from math import gcd
from collections import Counter
import time
import numpy as np

n = 4
edges = list(permutations(range(n), 2))
perms = list(permutations(range(n)))
Y = np.array(sorted((y for y in product(range(5), repeat=n) if reduce(gcd, y) == 1),
                    key=lambda y: (sum(y), y)), dtype=int)

def profiles():
    for b in product((1,2), repeat=len(edges)):
        if min(b) == max(b): continue
        a = [[0]*n for _ in range(n)]
        for (i,j), v in zip(edges,b): a[i][j] = v
        if any(tuple(a[s[i]][s[j]] for i,j in edges) < b for s in perms): continue
        lo = [[max([a[i][j]] + [a[i][k]+a[k][j]-1 for k in range(n)
                       if a[i][k] and a[k][j]]) for j in range(n)] for i in range(n)]
        if not ((Y @ (2*np.array(a)-lo) <= 0).all(axis=1)).any():
            yield a,lo

def solve(a,lo,p,deadline):
    # A branch is an equality space in a linear chart. Only pair
    # differences and orientation forms are needed, up to invertible scaling.
    special = set()
    def note(m):
        m = abs(m)
        if m > 1: special.add(m)
    def norm(f):
        if p:
            t = next((v%p for v in f if v%p),0)
            if not t: return ()
            h = pow(t,-1,p)
            return tuple(v*h%p for v in f)
        g = reduce(gcd,f,0)
        if not g: return ()
        note(g)
        if next(v for v in f if v) < 0: g = -g
        return tuple(v//g for v in f)
    d = sum(map(sum,a))-3
    O = (0,)*d
    units = iter(tuple(int(j==k) for j in range(d)) for k in range(d))
    A = [[[(O if i==0 and t==0 else next(units)) for t in range(a[i][j])]
           for j in range(n)] for i in range(n)]
    def plus(u,v): return tuple(x+y for x,y in zip(u,v))
    def minus(u,v): return tuple(x-y for x,y in zip(u,v))
    initial = []
    pos = {}
    def idx(f):
        v = norm(f)
        if v not in pos:
            pos[v] = len(initial)
            initial.append(v)
        return pos[v]
    D = {idx(minus(z[0],z[1])) for row in A for z in row if len(z)==2}
    D.update(idx(plus(x,y)) for i,j in edges if i<j for x in A[i][j] for y in A[j][i])
    cells = []
    for i in range(n):
        for j in range(n):
            t = A[i][j]+[plus(x,y) for k in range(n) for x in A[i][k] for y in A[k][j]]
            cells.append([[idx(minus(x,y)) for y in t[:h]] for h,x in enumerate(t)])
    stats=Counter()
    duals=Counter()
    seen=set()
    def visit(V):
        if time.monotonic() > deadline: raise TimeoutError
        Z = sum(1<<k for k,f in enumerate(V) if not f)
        if Z in seen: return
        seen.add(Z)
        stats['flats']+=1
        barred = {V[k] for k in D}
        if () in barred:
            stats['impossible']+=1
            return
        rep={f:k for k,f in enumerate(V) if f}
        bits=[0 if f in barred or not f else 1<<rep[f] for f in V]
        # An option (c,S) witnesses union size >= c when none of the
        # hyperplanes in S vanish. Exhaust all cliques of distinct forms.
        opts=[]
        upper=[]
        generic=[]
        for ij,C in enumerate(cells):
            i,j=divmod(ij,n)
            distinct=[]
            rows=[]
            for h,row in enumerate(C):
                if any(not V[row[l]] for l in distinct): continue
                rows.append([bits[row[l]] for l in distinct])
                distinct.append(h)
            best=[None]*(len(rows)+1)
            best[0]=0
            cl=[0]
            for h,row in enumerate(rows):
                adj=[0]
                for b in row: adj += [s|b for s in adj]
                ext=[s|t for s,t in zip(cl,adj)]
                for k,s in enumerate(ext):
                    c=1+k.bit_count()
                    if best[c] is None or s.bit_count()<best[c].bit_count(): best[c]=s
                cl+=ext
            c0=max([lo[i][j]]+[c for c,s in enumerate(best) if s==0])
            assert c0<=len(rows)
            opts.append([(c-c0,best[c]) for c in range(c0+1,len(rows)+1)])
            upper.append(2*a[i][j]-c0)
            generic.append(2*a[i][j]-len(rows))
        U=np.array(upper).reshape(n,n)
        yu=Y@U
        ok=np.flatnonzero((yu<=0).all(axis=1))
        if len(ok):
            duals[tuple(map(int,Y[ok[0]]))]+=1
            return
        eligible=np.flatnonzero(((Y@np.array(generic).reshape(n,n))<=0).all(axis=1))
        if not len(eligible):
            raise ValueError(('no small generic dual',generic))
        # For a generic dual, ensure enough additional distinctions in
        # each offending column. A bad realization must hit the resulting cut.
        def score(t):
            return ((yu[t]>0).sum(), np.count_nonzero(Y[t]), sum(Y[t]))
        chosen=sorted(eligible,key=score)[:12]
        cut=None
        for t in chosen:
            y=tuple(map(int,Y[t]))
            s=0
            for j in range(n):
                need=int(yu[t,j])
                got=[0]*n
                while need>0:
                    best=None
                    for i in range(n):
                        if not y[i]: continue
                        for inc,mask in opts[n*i+j]:
                            gain=y[i]*(inc-got[i])
                            if gain<=0: continue
                            cost=(mask & ~s).bit_count()
                            key=(cost/min(need,gain),cost,-gain)
                            if best is None or key<best[0]: best=(key,i,inc,mask,gain)
                    assert best is not None
                    _,i,got_i,mask,gain=best
                    got[i]=got_i
                    s|=mask
                    need-=gain
            assert s
            if cut is None or s.bit_count()<cut.bit_count(): cut=s
            if cut.bit_count()==1: break
        stats['branch']+=1
        while cut:
            b=cut & -cut
            cut-=b
            v=V[b.bit_length()-1]
            k=min((k for k,c in enumerate(v) if c),key=lambda k:abs(v[k]))
            h=v[k]
            if not p: note(h)
            def restrict(f):
                if not f: return ()
                return norm(tuple(h*c-f[k]*z for l,(c,z) in enumerate(zip(f,v)) if l!=k))
            mp={f:restrict(f) for f in set(V)}
            visit(tuple(mp[f] for f in V))
    try:
        visit(tuple(initial))
        status='certified'
    except TimeoutError:
        status='timeout'
    except ValueError as ex:
        status=str(ex)
    return status,stats,special,duals

ps=list(profiles())
print("profiles:",len(ps),flush=True)
for a,lo in ps:
    label=','.join(''.join(map(str,row)) for row in a)
    end=time.monotonic()+14
    status,st,ints,du=solve(a,lo,0,end)
    primes=sorted({q for m in ints for q in range(2,m+1)
                   if m%q==0 and all(q%z for z in range(2,int(q**0.5)+1))})
    small=[]
    if status=='certified':
        for q in primes:
            if any(a[i][j]+a[j][i]>q for i,j in edges):
                small.append((q,'orientation impossible'))
            else:
                s,ss,_,dd=solve(a,lo,q,end)
                small.append((q,s,ss['flats']))
    print(label,status,dict(st),"scale/pivot exceptions",primes,"exception tests",small,
          "duals used",len(du),flush=True)
```
