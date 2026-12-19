```python
from itertools import combinations as comb, combinations_with_replacement as cwr, product, permutations
from functools import lru_cache
from collections import Counter
import hashlib, time
from pysat.solvers import Solver
import numpy as np

start = time.monotonic()
P = ((0,6,1,5,2,4,3), (6,0,5,1,4,2,3))
H = ([(h,) for h in comb(range(5),3)] +
     [(h,(j,)) for h in comb(range(5),2) for j in range(5)] +
     [tuple((j,) for j in h) for h in cwr(range(5),3)])
assert len(set(H)) == 95

bad = [w for w in product(range(2),repeat=7)
       if any(all(w[min(i,j)] >= w[max(i,j)] for i,j in zip(p,p[1:])) for p in P)]

@lru_cache(None)
def geometry(m,n):
    out=[]
    for I in comb(range(m+n),m):
        I=set(I)
        word=tuple(int(k not in I) for k in range(m+n))
        def contains(p):
            it=iter(word)
            return all(x in it for x in p)
        if any(contains(p) for p in bad): continue
        ii=iter(range(m)); jj=iter(range(m,m+n))
        seq=tuple(next((ii,jj)[x]) for x in word)
        pos={v:t for t,v in enumerate(seq)}
        # Minimal blue blocking clauses for this exact two-column projection.
        candidates=set()
        for S in comb(seq,7):
            for p in P:
                edges=[]
                for a,b in zip(p,p[1:]):
                    u,v=S[min(a,b)],S[max(a,b)]
                    if u<m<=v: edges.append(u*n+v-m)
                assert edges
                candidates.add(frozenset(edges))
        mins=[]
        for e in sorted(candidates,key=lambda x:(len(x),sorted(x))):
            if not any(t<=e for t in mins): mins.append(e)
        out.append((tuple(pos[i]<pos[m+j] for i in range(m) for j in range(n)),
                    tuple(tuple(sorted(e)) for e in mins)))
    return out

class CNF:
    def __init__(self): self.n=1; self.f=[[1]]
    def var(self): self.n+=1; return self.n
    def add(self,*l):
        s=set(l)
        if 1 in s or any(-i in s for i in s): return
        s.discard(-1); self.f.append(sorted(s,key=abs))
    def one(self,x):
        self.add(*x)
        for a,b in comb(x,2): self.add(-a,-b)
    def both(self,a,b):
        if a==1: return b
        if b==1 or a==b: return a
        if -1 in (a,b) or a==-b: return -1
        z=self.var()
        self.add(-z,a); self.add(-z,b); self.add(z,-a,-b)
        return z

@lru_cache(None)
def base(sz):
    C=CNF()
    cols=[list(range(sum(sz[:j]),sum(sz[:j+1]))) for j in range(5)]
    V=range(27)
    O={(u,u):-1 for u in V}
    B={(u,v):-1 for u in V for v in V}
    for col in cols:
        for u,v in comb(col,2): O[u,v]=1; O[v,u]=-1
    for i,j in comb(range(5),2):
        pairs=list(product(cols[i],cols[j]))
        menu=geometry(sz[i],sz[j])
        sels=[C.var() for _ in menu]
        C.add(*sels)
        for k,(u,v) in enumerate(pairs):
            a=[s for s,(o,_) in zip(sels,menu) if o[k]]
            b=[s for s,(o,_) in zip(sels,menu) if not o[k]]
            x=C.var() if a and b else (1 if a else -1)
            O[u,v]=x; O[v,u]=-x
            if a and b:
                C.add(-x,*a); C.add(x,*b)
                for s in a: C.add(-s,x)
                for s in b: C.add(-s,-x)
            if j-i in (2,3): B[u,v]=x
            elif x!=-1:
                B[u,v]=C.var()
                C.add(-B[u,v],x)
        if j-i in (1,4):
            for s,(_,clauses) in zip(sels,menu):
                for cl in clauses: C.add(-s,*(B[pairs[k]] for k in cl))
    for u,v,w in comb(V,3):
        C.add(-O[u,v],-O[v,w],-O[w,u]); C.add(O[u,v],O[v,w],O[w,u])
    for j in range(1,5):
        for v in cols[j]: C.add(*(B[u,v] for u in cols[j-1]))
    two={}
    for j in (0,2):
        for u,v in product(cols[j],cols[j+2]):
            terms=[C.both(B[u,w],B[w,v]) for w in cols[j+1]]
            z=C.var(); C.add(-z,*terms)
            for x in terms: C.add(-x,z)
            two[u,v]=z
    for u,v in product(cols[0],cols[4]):
        terms=[C.both(two[u,w],two[w,v]) for w in cols[2]]
        for x in terms: C.add(-x,-B[u,v])
        C.add(-O[u,v],B[u,v],*terms)
    # D_k(u,v) starts u,v and F_k(u,v) starts v,u, with u<v in host order.
    E={(u,v):C.both(O[u,v],-B[u,v]) for u,v in permutations(V,2)}
    D=F=E
    for k in range(3,8):
        dn={}; fn={}
        for u,v in permutations(V,2):
            r=E[u,v]
            for direct,prev,out in ((True,F,dn),(False,D,fn)):
                z=-1
                if r!=-1:
                    terms=[]
                    for w in V:
                        if w in (u,v): continue
                        g,h=(O[u,w],prev[w,v]) if direct else (O[w,v],prev[u,w])
                        if -1 not in (g,h): terms.append((g,h))
                    if terms:
                        if k<7: z=C.var()
                        for g,h in terms: C.add(-r,-g,-h,z)
                out[u,v]=z
        D,F=dn,fn
    return C.n,C.f,cols,O,B

def grid(h):
    hs=h+((),)*(6-len(h))
    sz=tuple(sum(c not in x for x in hs) for c in range(5))
    nv,clauses,cols,O,B=base(sz)
    C=CNF(); C.n=nv; C.f=list(clauses)
    Y={}
    for c,col in enumerate(cols):
        rr=[r for r in range(6) if c not in hs[r]]
        for r in rr:
            group=[C.var() for u in col]
            for u,x in zip(col,group): Y[r,u]=x
            C.one(group)
        for u in col: C.one([Y[r,u] for r in rr])
    for r,hole in enumerate(hs):
        cc=[i for i in range(5) if i not in hole]
        for i,j in zip(cc,cc[1:]):
            for u,v in product(cols[i],cols[j]): C.add(-Y[r,u],-Y[r,v],B[u,v])
        for s in range(r):
            if hs[s]!=hole: continue
            col=cols[cc[0]]
            for a,u in enumerate(col):
                for v in col[:a+1]: C.add(-Y[s,u],-Y[r,v])
    return C,O,B

def verify_model(model,O,B):
    pos=set(x for x in model if x>0)
    def val(x): return (abs(x) in pos)==(x>0)
    seq=sorted(range(27),key=lambda v:sum(val(O[u,v]) for u in range(27)))
    assert all(val(O[u,v]) for u,v in comb(seq,2))
    M=np.zeros((27,27),dtype=np.int64)
    for i,j in comb(range(27),2): M[i,j]=val(B[seq[i],seq[j]])
    counts=[0,0]
    for S in comb(range(27),7):
        for t,p in enumerate(P):
            counts[t]+=all(not M[S[min(i,j)],S[max(i,j)]] for i,j in zip(p,p[1:]))
    blue=int((M*np.linalg.matrix_power(M,4)).sum())
    bits=''.join(str(M[i,j]) for i,j in comb(range(27),2))
    print("CANDIDATE lex bits",bits,"counts",counts,blue,flush=True)
    assert counts==[0,0] and blue==0

def check_rup(f,proof):
    adds=0
    with Solver(name='m22',bootstrap_with=f) as ck:
        for line in proof:
            if line.startswith('d'): continue
            ints=list(map(int,line.split()))
            assert ints[-1]==0
            cl=ints[:-1]
            ok,_=ck.propagate(assumptions=[-x for x in cl])
            assert not ok, ('not RUP',adds,cl)
            adds+=1
            if not cl: return adds
            ck.add_clause(cl)
        ok,_=ck.propagate()
        assert not ok, 'missing final conflict'
        return adds

status={}
order=list(dict.fromkeys([0,9,10,37,60,78,94,*range(95)]))
for idx in order:
    if time.monotonic()-start>252: break
    C,O,B=grid(H[idx])
    with Solver(name='g4',bootstrap_with=C.f,with_proof=True) as s:
        s.conf_budget(16000)
        ans=s.solve_limited()
        if ans is True:
            verify_model(s.get_model(),O,B); status[idx]='SAT'; break
        if ans is False:
            proof=s.get_proof() or []
            adds=check_rup(C.f,proof)
            status[idx]='checked'
            print(idx,H[idx],"checked",adds,"sha256",hashlib.sha256(('\n'.join(proof)+'\n').encode()).hexdigest()[:16],flush=True)
        else:
            status[idx]='budget'
            print(idx,H[idx],"budget",s.accum_stats()['conflicts'],flush=True)
    base.cache_clear()
print("SUMMARY",Counter(status.values()),"not started",95-len(status),"elapsed",round(time.monotonic()-start,1),flush=True)
```
