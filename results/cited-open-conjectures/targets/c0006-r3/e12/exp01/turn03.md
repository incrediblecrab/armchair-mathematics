```python
import ctypes
import itertools as it
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path

import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
deadline = start + 265
pairs = ("AB", "AC", "BE", "CD", "DE")
tmp = tempfile.TemporaryDirectory()
native = None
if shutil.which("cc"):
    lib = Path(tmp.name) / "dp.so"
    subprocess.run(["cc", "-O3", "-shared", "-fPIC", "-x", "c", "-", "-o", str(lib)],
                   input=r"""
#include <stdint.h>
void dp(int n,const uint8_t *b,int16_t *l,int16_t *r) {
    for(int i=n-1;i>=0;i--) {
        int h=i*n+i;
        l[h]=r[h]=1;
        for(int j=i+1;j<n;j++){
            ++h;
            int a=l[h-1], c=r[h+n];
            l[h]=b[h] && 1+c>a ? 1+c : a;
            r[h]=b[h] && 1+a>c ? 1+a : c;
        }
    }
}""", text=True, check=True)
    native = ctypes.CDLL(str(lib)).dp
    native.argtypes = [ctypes.c_int, np.ctypeslib.ndpointer(np.uint8, flags="C_CONTIGUOUS"),
                       np.ctypeslib.ndpointer(np.int16, flags="C_CONTIGUOUS"),
                       np.ctypeslib.ndpointer(np.int16, flags="C_CONTIGUOUS")]
    native.restype = None

def dp(M):
    b = np.ascontiguousarray(M, dtype=np.uint8)
    n = len(b)
    L = np.zeros((n,n), np.int16)
    R = np.zeros_like(L)
    if native is not None:
        native(n,b,L,R)
    else:
        ii = np.arange(n)
        L[ii,ii] = R[ii,ii] = 1
        for d in range(1,n):
            i = ii[:-d]; j = i+d
            a = L[i,j-1]; c = R[i+1,j]
            L[i,j] = np.maximum(a,(c+1)*b[i,j])
            R[i,j] = np.maximum(c,(a+1)*b[i,j])
    return L,R

typ = {a:i for i,a in enumerate("ABCDE")}
tab = np.eye(5,dtype=bool)
for a,b in pairs:
    tab[typ[a],typ[b]] = tab[typ[b],typ[a]] = True

def types(w):
    return np.fromiter((typ[c] for c in w),int)

def seed(t):
    return "AB"*t + "A" + "E"*(t+1) + "DC"*t

def zig(xs):
    return [xs[i//2] if i%2==0 else xs[-1-i//2] for i in range(len(xs))]

def trace(M,L,R,i,j,m):
    left = True
    p = []
    while m > 1:
        if left:
            p.append(i)
            while j>i and not (M[i,j] and R[i+1,j]>=m-1):
                j -= 1
            assert j>i
            i += 1
        else:
            p.append(j)
            while i<j and not (M[i,j] and L[i,j-1]>=m-1):
                i += 1
            assert i<j
            j -= 1
        left = not left
        m -= 1
    p.append(i if left else j)
    assert p==zig(sorted(p)) and all(M[a,b] for a,b in zip(p,p[1:]))
    return p

def search(w,t):
    n=len(w); B=n+1; q=2*t+1; m=q+1
    v=types(w); C=tab[v[:,None],v]
    score=int(dp(C)[0][:,-1].max())
    stats=Counter()
    if score>=m:
        return "CORE",stats
    assert score==q
    def guard(lo,hi):
        return ([-(n+lo)] if lo else []) + ([n+hi] if hi<=n else [])
    pi=zig(list(range(m)))
    neigh=[[] for _ in pi]
    for a,b in zip(pi,pi[1:]):
        neigh[a].append(b); neigh[b].append(a)
    with Solver(name="g4") as s:
        for h in range(1,n):
            s.add_clause([-(n+h+1),n+h])
        for pair in pairs:
            K=[i+1 for i,c in enumerate(w) if c in pair]
            if len(K)!=q: continue
            for x in range(1,n+1):
                if x in K: continue
                U=sorted(K+[x])
                red=[U[j] for j in neigh[U.index(x)] if not C[x-1,U[j]-1]]
                assert red
                s.add_clause([-x]+[-a for a in red])
            for rank in range(q+1):
                lo=K[rank-1] if rank else 0
                hi=K[rank] if rank<q else n+1
                U=K[:rank]+[0]+K[rank:]
                s.add_clause(guard(lo,hi)+[U[j] for j in neigh[rank]])
        for g in range(n+1):
            ids=list(range(1,g+1))+[0]+list(range(g+1,n+1))
            idx=np.array(ids)-1
            base=C[np.ix_(idx,idx)].copy()
            base[g,:]=base[:,g]=False
            ass=([n+g] if g else []) + ([-(n+g+1)] if g<n else [])
            while s.solve(assumptions=ass):
                if time.monotonic()>=deadline:
                    return "LIMIT",stats
                stats["models"]+=1
                pos={x for x in s.get_model() if 1<=x<=n}
                sel=np.array([v in pos for v in ids])
                M=base | (sel[:,None] & sel[None,:])
                M[g,:]=M[:,g]=~sel
                L,R=dp(M)
                top=int(L[:,-1].max())
                if top<=q:
                    red=~M
                    np.fill_diagonal(red,False)
                    triples=sum(int(np.count_nonzero(red[i,j+1:] & red[j,j+1:]))
                                for i in range(B) for j in range(i+1,B) if red[i,j])
                    assert triples==0 and top==q
                    return "HIT",dict(t=t,word=w,gap=g,S=sorted(pos),maxAP=top,redTriangles=triples)
                starts=np.flatnonzero(L[:,-1]>=m)
                chosen=starts if len(starts)<=8 else starts[np.linspace(0,len(starts)-1,8,dtype=int)]
                batch=set()
                for i0 in chosen:
                    i=int(i0)
                    j0=i+int(np.searchsorted(L[i,i:],m))
                    for j in {j0,B-1}:
                        p=trace(M,L,R,i,j,m)
                        lits=set()
                        for a,b in zip(p,p[1:]):
                            if a==g: lits.add(ids[b])
                            elif b==g: lits.add(ids[a])
                            elif not base[a,b]: lits.update((-ids[a],-ids[b]))
                        assert all((x not in pos if x>0 else -x in pos) for x in lits)
                        if g in p:
                            lo=max((ids[a] for a in p if a<g),default=0)
                            hi=min((ids[a] for a in p if a>g),default=n+1)
                            lits.update(guard(lo,hi))
                        batch.add(tuple(sorted(lits)))
                for clause in sorted(batch): s.add_clause(clause)
                stats["cuts"]+=len(batch)
            stats["gaps"]+=1
    return "UNSAT",stats

rng=np.random.default_rng(413)
for n in range(3,10):
    for _ in range(6):
        X=np.triu(rng.integers(0,2,(n,n),dtype=np.uint8),1)
        M=X|X.T
        oracle=1
        for m in range(2,n+1):
            for U in it.combinations(range(n),m):
                p=zig(U)
                if all(M[a,b] for a,b in zip(p,p[1:])):
                    oracle=m
                    break
            else:
                break
        assert int(dp(M)[0][:,-1].max())==oracle

clone=Counter()
for t in range(2,33):
    w=seed(t); q=2*t+1
    for g in range(len(w)+1):
        best=len(w)+1
        for a in dict.fromkeys(w[max(0,g-1):g+1]+"ABCDE"):
            v=types(w[:g]+a+w[g:])
            top=int(dp(tab[v[:,None],v])[0][:,-1].max())
            assert top>=q+1
            best=min(best,top)
            if best==q+1: break
        clone[best-q]+=1
print("seed clone: minimum excess histogram over all gaps",dict(clone),flush=True)

def binary_orders(x,y,a,b):
    out={x*a+y*b,y*b+x*a}
    for u,v,h,k in [(x,y,a,b),(y,x,b,a)]:
        m=min(h,k)
        s=(u+v)*m+u*(h-m)+v*(k-m)
        out.update((s,s[::-1]))
    return sorted(out)

def variants(t):
    counts=Counter(seed(t))
    out=set()
    for p,h in it.combinations(pairs,2):
        if set(p)&set(h): continue
        lone,=set(counts)-set(p+h)
        X=binary_orders(*p,*(counts[a] for a in p))
        Y=binary_orders(*h,*(counts[a] for a in h))
        for x,y in it.product(X,Y):
            for parts in it.permutations((x,y,lone*counts[lone])):
                out.add("".join(parts))
    return sorted(out)

total=Counter()
for t in range(2,33):
    words=variants(t)
    tally=Counter()
    for w in words:
        if time.monotonic()>=deadline: break
        status,stats=search(w,t)
        if status=="HIT":
            print("COUNTEREXAMPLE",stats,flush=True)
            raise SystemExit
        if status=="LIMIT": break
        tally[status]+=1
        tally.update(stats)
    total.update(tally)
    complete=tally["CORE"]+tally["UNSAT"]==len(words)
    print("three-block",t,len(words),dict(tally),"complete",complete,
          "seconds",round(time.monotonic()-start,2),flush=True)
    if not complete: break
print("three-block total",dict(total),flush=True)
tmp.cleanup()
```
