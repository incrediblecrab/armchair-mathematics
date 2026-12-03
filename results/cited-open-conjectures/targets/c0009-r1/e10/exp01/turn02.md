```python
from pathlib import Path
import tempfile, sys, time
from itertools import combinations
work = next(p for p in Path(".").glob("p7c5_grid_*") if (p/"grid.py").is_file())
src = r'''
from grid import hole_patterns, sizes, pair_geometry
from itertools import combinations, permutations, product
from pysat.solvers import Solver
from pathlib import Path
import gzip, hashlib, time

class CNF:
    def __init__(self):
        self.n = 1
        self.f = [[1]]
    def var(self):
        self.n += 1
        return self.n
    def add(self,*lits):
        s = set(lits)
        if 1 in s or any(-x in s for x in s):
            return
        s.discard(-1)
        self.f.append(sorted(s,key=abs))
    def one(self,x):
        self.add(*x)
        for a,b in combinations(x,2):
            self.add(-a,-b)
    def both(self,a,b):
        if a==1: return b
        if b==1 or a==b: return a
        if -1 in (a,b) or a==-b: return -1
        v=self.var()
        self.add(-v,a); self.add(-v,b); self.add(v,-a,-b)
        return v

def instance(holes, rows=True):
    C=CNF()
    sz=sizes(holes)
    cols=[[(i,k) for k in range(s)] for i,s in enumerate(sz)]
    V=sum(cols,[])
    O={(u,u):-1 for u in V}
    for col in cols:
        for u,v in combinations(col,2):
            O[u,v]=1; O[v,u]=-1
    for i,j in combinations(range(5),2):
        words,_=pair_geometry(sz[i],sz[j])
        orders=[]
        for word in words:
            its=[iter(cols[i]),iter(cols[j])]
            orders.append({next(its[b]):k for k,b in enumerate(word)})
        free=[]
        for u,v in product(cols[i],cols[j]):
            vals={o[u]<o[v] for o in orders}
            lit=C.var() if len(vals)==2 else (1 if True in vals else -1)
            O[u,v]=lit; O[v,u]=-lit
            if len(vals)==2: free.append((u,v))
        if free:
            sels=[C.var() for _ in words]
            C.add(*sels)
            for u,v in free:
                x=O[u,v]
                for want in (True,False):
                    compatible=[]
                    for s,o in zip(sels,orders):
                        if (o[u]<o[v])==want:
                            compatible.append(s)
                            C.add(-s,x if want else -x)
                    C.add(-x if want else x,*compatible)
    for u,v,w in combinations(V,3):
        C.add(-O[u,v],-O[v,w],-O[w,u])
        C.add(O[u,v],O[v,w],O[w,u])
    # B is directed: a blue edge must increase both rank and host position.
    B={}
    for u,v in permutations(V,2):
        gap=v[0]-u[0]
        if gap<=0 or O[u,v]==-1: x=-1
        elif gap in (2,3): x=O[u,v]
        else:
            x=C.var()
            C.add(-x,O[u,v])
        B[u,v]=x
    for j in range(1,5):
        for v in cols[j]:
            C.add(*(B[u,v] for u in cols[j-1]))
    # Exact two-step witnesses and exact 1-to-5 closure rule.
    two={}
    for j in (0,2):
        for u,v in product(cols[j],cols[j+2]):
            terms=[C.both(B[u,w],B[w,v]) for w in cols[j+1]]
            z=C.var()
            C.add(-z,*terms)
            for t in terms: C.add(-t,z)
            two[u,v]=z
    for u,v in product(cols[0],cols[4]):
        terms=[C.both(two[u,w],two[w,v]) for w in cols[2]]
        for t in terms: C.add(-t,-B[u,v])
        C.add(-O[u,v],B[u,v],*terms)
    # A directed red literal means: earlier endpoint u, later endpoint v.
    E={(u,v):C.both(O[u,v],-B[u,v]) for u,v in permutations(V,2)}
    D=E; F=E
    for k in range(3,8):
        dn={}; fn={}
        for u,v in permutations(V,2):
            red=E[u,v]
            for direct,prev,out in ((True,F,dn),(False,D,fn)):
                z=-1
                if red!=-1:
                    terms=[]
                    for w in V:
                        if w==u or w==v: continue
                        g,h=(O[u,w],prev[w,v]) if direct else (O[w,v],prev[u,w])
                        if -1 not in (g,h): terms.append((g,h))
                    if terms:
                        if k<7: z=C.var()
                        for g,h in terms: C.add(-red,-g,-h,z)
                out[u,v]=z
        D,F=dn,fn
    if rows:
        hs=holes+((),)*(6-len(holes))
        Y={}
        for c in range(5):
            rr=[r for r,h in enumerate(hs) if c not in h]
            for r in rr:
                group=[C.var() for _ in cols[c]]
                for u,x in zip(cols[c],group): Y[r,u]=x
                C.one(group)
            for u in cols[c]: C.one([Y[r,u] for r in rr])
        for r,h in enumerate(hs):
            cc=[c for c in range(5) if c not in h]
            for i,j in zip(cc,cc[1:]):
                for u,v in product(cols[i],cols[j]):
                    C.add(-Y[r,u],-Y[r,v],B[u,v])
            for s in range(r):
                if hs[s]==h:
                    col=cols[cc[0]]
                    for a,u in enumerate(col):
                        for v in col[:a+1]: C.add(-Y[s,u],-Y[r,v])
    return C,V,O,B

def certificate(model,V,O,B):
    from itertools import combinations
    import numpy as np
    pos=set(x for x in model if x>0)
    def val(x): return (abs(x) in pos)==(x>0)
    seq=sorted(V,key=lambda v:sum(val(O[u,v]) for u in V))
    assert all(val(O[u,v]) for u,v in combinations(seq,2))
    M=np.zeros((27,27),dtype=np.int64)
    for i,j in combinations(range(27),2): M[i,j]=val(B[seq[i],seq[j]])
    counts=[0,0]
    for s in combinations(range(27),7):
        for t,p in enumerate(((0,6,1,5,2,4,3),(6,0,5,1,4,2,3))):
            if all(not M[min(s[i],s[j]),max(s[i],s[j])] for i,j in zip(p,p[1:])):
                counts[t]+=1
    blue=int((M*np.linalg.matrix_power(M,4)).sum())
    bits=''.join(str(M[i,j]) for i,j in combinations(range(27),2))
    print("MODEL rank word",seq,"red",counts,"blue",blue,"bits",bits,flush=True)
    assert counts==[0,0] and blue==0

def trial(i,budget=10000,rows=True,engine='g4'):
    root=Path(__file__).parent
    holes=list(hole_patterns())[i]
    C,V,O,B=instance(holes,rows)
    tag=('%02d'%i) if rows else 'base'+''.join(map(str,sizes(holes)))
    start=time.monotonic()
    with Solver(name=engine,bootstrap_with=C.f,with_proof=True) as s:
        s.conf_budget(budget)
        ans=s.solve_limited()
        print(tag,holes,"vars",C.n,"clauses",len(C.f),"answer",ans,
              "conflicts",s.accum_stats()['conflicts'],"sec",round(time.monotonic()-start,2),flush=True)
        if ans is True:
            certificate(s.get_model(),V,O,B)
        if ans is False:
            proof=s.get_proof() or []
            data=('\n'.join(proof)+'\n').encode()
            (root/(tag+'.drup.gz')).write_bytes(gzip.compress(data,compresslevel=1,mtime=0))
            print("proof lines",len(proof),"sha256",hashlib.sha256(data).hexdigest(),flush=True)
    return ans
'''
(work/"gridsat.py").write_text(src)
sys.path.insert(0,str(work.resolve()))
from gridsat import trial
for i in [0,9,10,37,60,78,94]:
    if trial(i,20000) is True: break
```
