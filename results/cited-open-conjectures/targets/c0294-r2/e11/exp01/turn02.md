```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="fivepartite-score24-"))
src = r'''
from itertools import combinations, permutations
from functools import lru_cache
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType
from time import monotonic
import hashlib

V = range(15)
def parts(n, bound=3):
    if n == 0:
        yield ()
    for i in range(bound,n+1):
        for p in parts(n-i,i):
            yield (i,)+p
shapes = [(h,)+p for h in range(3,13) for p in parts(15-h) if p]
cases = ((1,1,0),(0,1,5),(0,2,2))

class CNF:
    def __init__(self):
        self.n = 0
        self.cl = []
    def var(self):
        self.n += 1
        return self.n
    def card(self, xs, bound, equal=False):
        enc = CardEnc.equals if equal else CardEnc.atmost
        z = enc(lits=list(xs),bound=bound,top_id=self.n,encoding=EncType.seqcounter)
        self.n = max(self.n,z.nv)
        self.cl.extend(z.clauses)
    def unary(self, xs):
        if len(xs)==1:
            return xs
        n=len(xs)//2
        a,b=self.unary(xs[:n]),self.unary(xs[n:])
        y=[self.var() for _ in xs]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                if i+j:
                    self.cl.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[y[i+j-1]])
                if i+j<len(y):
                    self.cl.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-y[i+j]])
        return y

def lengths(f):
    unseen=(1<<15)-1
    ls=[]
    while unseen:
        u=(unseen&-unseen).bit_length()-1
        k=0
        while unseen>>u&1:
            unseen ^= 1<<u
            u=f[u]
            k+=1
        ls.append(k)
    return tuple(sorted(ls,reverse=True))

@lru_cache(maxsize=3)
def exchanges(shape, radius):
    s=[]
    for h in shape:
        i=len(s)
        s+=list(range(i+1,i+h))+[i]
    orig=lengths(s)
    out=[]
    for k in range(2,radius+1):
        perm=[p for p in permutations(range(k)) if all(i!=j for i,j in enumerate(p))]
        for ix in combinations(V,k):
            for p in perm:
                es=tuple((u,s[ix[j]]) for u,j in zip(ix,p))
                if any(u==v for u,v in es):
                    continue
                f=s.copy()
                for u,v in es:
                    f[u]=v
                ls=lengths(f)
                if min(ls)>=3 and (len(ls)<len(orig) or (len(ls)==len(orig) and ls>orig)):
                    out.append(es)
    return s,out

def formula(case,shape,radius=4):
    z=CNF()
    a,same={},{}
    for u,v in combinations(V,2):
        x,y,t=z.var(),z.var(),z.var()
        a[u,v],a[v,u],same[u,v],same[v,u]=x,y,t,t
        z.cl.extend(([x,y,t],[-x,-y],[-x,-t],[-y,-t]))
    for u in V:
        z.card([same[u,v] for v in V if v!=u],2,True)
    for u,v,w in combinations(V,3):
        x,y,t=same[u,v],same[v,w],same[w,u]
        z.cl.extend(([-x,-y,t],[-y,-t,x],[-t,-x,y]))
    s,exc=exchanges(shape,radius)
    z.cl.extend([a[u,s[u]]] for u in V)
    z.cl.extend([-a[e] for e in es] for es in exc)
    deg=[z.unary([a[u,v] for v in V if u!=v]) for u in V]
    def lo(u,k,*cond):
        z.cl.append(list(cond)+[deg[u][k-1]])
    def hi(u,k,*cond):
        z.cl.append(list(cond)+[-deg[u][k]])
    if case==(1,1,0):
        lo(0,10)
        hi(0,10)
        rare=[]
        for u in range(1,15):
            e=z.var()
            rare.append(e)
            lo(u,3)
            hi(u,9)
            lo(u,5,e)
            hi(u,7,e)
        z.card(rare,1)
    else:
        # Roles X (smaller side), T (separator), Y (larger side).
        # T0 is 0; in both surviving patterns the two T's share a class.
        X,T,Y=([z.var() for _ in V] for _ in range(3))
        z.cl.append([T[0]])
        z.card(T,2,True)
        h=5 if case==(0,1,5) else 4
        z.card(X,h,True)
        for u in V:
            x,t,y=X[u],T[u],Y[u]
            z.cl.extend(([x,t,y],[-x,-t],[-t,-y],[-x,-y]))
            if u:
                z.cl.append([-t,same[0,u]])
            for v in V:
                if v==u:
                    continue
                z.cl.extend(([-t,-X[v],a[u,v]],[-y,-X[v],-a[u,v]]))
                if h==5:
                    z.cl.append([-t,-Y[v],-a[u,v]])
        # For h=5 the sum caps on X,Y are 19,39: X uses 3,4,4,4,4
        # and Y uses 4,5,...,5. For h=4 the cap 14 forces 3,3,4,4
        # on X; all others then have m>=5. All arcs T->X are forced.
        ex,ey=[],[]
        for u in V:
            b=z.var()
            ex.append(b)
            hi(u,9,-X[u])
            hi(u,8,-X[u],b)
            lo(u,5,-T[u])
            hi(u,7,-T[u])
            if h==5:
                c=z.var()
                ey.append(c)
                lo(u,4,-Y[u])
                lo(u,5,-Y[u],c)
            else:
                lo(u,5,-Y[u])
                hi(u,7,-Y[u])
        z.card(ex,1 if h==5 else 2)
        if ey:
            z.card(ey,1)
    return z,a,s

def ham(out):
    # F[S] is a bitset of possible endpoints of a path from 0 covering S.
    n=len(out)
    F=[0]*(1<<n)
    F[1]=1
    for S in range(1,1<<n,2):
        e=F[S]
        while e:
            bit=e&-e
            e-=bit
            t=out[bit.bit_length()-1]&~S
            while t:
                b=t&-t
                t-=b
                F[S|b]|=b
    pre=sum(1<<u for u in V if out[u]&1)
    ends=F[-1]&pre
    if not ends:
        return None
    S=(1<<n)-1
    path=[]
    while S!=1:
        b=ends&-ends
        u=b.bit_length()-1
        path.append(u)
        S^=b
        ends=F[S]&sum(1<<v for v in V if out[v]&b)
        assert ends
    path=[0]+path[::-1]
    assert len(set(path))==n and all(out[u]>>v&1 for u,v in zip(path,path[1:]+[0]))
    return path

def probe(case,shape,budget=15000):
    t=monotonic()
    z,a,s=formula(case,shape)
    with Glucose4(bootstrap_with=z.cl,with_proof=True) as g:
        g.conf_budget(budget)
        result=g.solve_limited()
        print(case,shape,"clauses",len(z.cl),"result",result,"conflicts",g.accum_stats()["conflicts"],
              "sec",round(monotonic()-t,2),end=" ")
        if result is False:
            p=g.get_proof()
            print("proof lines",len(p))
        elif result is True:
            m=set(g.get_model())
            out=[sum(1<<v for v in V if v!=u and a[u,v] in m) for u in V]
            print("m",sorted(min(s,12-s) for s in map(int.bit_count,out)),"rows",out,"Hamilton DP",ham(out))
        else:
            print("undecided")
'''
(work / "local24.py").write_text(src)
print("workspace",work,flush=True)
exec(compile(src,"local24.py","exec"))
print("rooted shapes",len(shapes),shapes,flush=True)
for case in cases:
    for sh in ((3,12),(12,3),(7,8),(3,3,3,3,3)):
        probe(case,sh)
```
