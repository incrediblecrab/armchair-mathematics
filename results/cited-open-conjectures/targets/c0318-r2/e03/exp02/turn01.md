```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="ear-witness-"))
src = r'''
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import comb
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix

def cat(t):
    return comb(2*t,t)//(t+1)

class Data:
    def __init__(self,n):
        self.n=n
        full=self.full=(1<<n)-1
        edge=lambda a,b: tuple(sorted((a%n,b%n)))
        chords=[edge(i-1,i+1) for i in range(n)]
        chords+=sorted(set((a,b) for a,b in combinations(range(n),2)
                           if 2<=b-a<=n-2)-set(chords))
        cid=self.cid={c:i for i,c in enumerate(chords)}
        chordbit={c:1<<i for c,i in cid.items()}
        @cache
        def tri(a,b):
            if b-a<=2: return (0,)
            return tuple(x|y|f for t in range(a+1,b)
                         for f in [chordbit.get((a,t),0)|chordbit.get((t,b),0)]
                         for x in tri(a,t) for y in tri(t,b))
        ts=tri(0,n-1)
        assert len(ts)==len(set(ts))==cat(n-2)
        assert all(t.bit_count()==n-3 for t in ts)
        counts=Counter(t&full for t in ts)
        masks=self.masks=sorted(counts)
        self.w=counts
        idx=self.idx={m:i for i,m in enumerate(masks)}
        freq=self.freq=np.zeros((len(masks),len(chords)-n),dtype=np.int64)
        for t in ts:
            row=freq[idx[t&full]]
            u=t>>n
            while u:
                b=u&-u
                row[b.bit_length()-1]+=1
                u-=b
        self.q=freq/np.array([counts[m] for m in masks])[:,None]
        for j in range(3,n//2+1):
            h,k=cid[(0,j)]-n,cid[(1,j+1)]-n
            a,b=freq[:,h],freq[:,k]
            z=np.array([counts[m] for m in masks])-a-b
            assert np.all(z>=0)
            assert int(a.sum())==int(b.sum())==cat(j-1)*cat(n-j-1)
            print("n,j",n,j,"triangulations(neither,h,k)",tuple(map(int,(z.sum(),a.sum(),b.sum()))),
                  "positive classes",tuple(map(int,((z>0).sum(),(a>0).sum(),(b>0).sum()))),flush=True)
        tri.cache_clear()
        def orbit(m):
            rev=sum(((m>>i)&1)<<(-i%n) for i in range(n))
            return sorted({((v<<s)|(v>>(n-s)))&full for v in (m,rev) for s in range(n)})
        orbs=self.orbs=sorted({tuple(orbit(m)) for m in masks},key=lambda o:(o[0].bit_count(),o[0]))
        self.oi={m:i for i,o in enumerate(orbs) for m in o}
        self.target=[sum(counts[m] for m in o) for o in orbs]
        self.lengths=np.array([min(b-a,n-b+a) for a,b in chords[n:]])
        assert sum(counts[m] for m in masks if m&1)==cat(n-3)
        print("n",n,"masks",len(masks),"orbits",len(orbs),"star",cat(n-3),flush=True)

    def partition_columns(self):
        n,full,idx=self.n,self.full,self.idx
        @cache
        def choices(r):
            b=r&-r
            return tuple(m for m in self.masks if m&b and m&r==m)
        lens=self.lengths
        keys=[0,*sorted(set(map(int,lens)))]
        cols={j:{} for j in keys}
        oi=self.oi
        seen=0
        def rec(r,minorb,pack,qsum):
            nonlocal seen
            if not r:
                seen+=1
                typ=tuple(sorted(oi[m] for m in pack))
                cols[0].setdefault(typ,pack)
                bad=lens[qsum>1+1e-10]
                for j in keys[1:]:
                    if not np.any(bad==j): cols[j].setdefault(typ,pack)
                return
            for m in choices(r):
                if oi[m]>=minorb: rec(r^m,minorb,pack+(m,),qsum+self.q[idx[m]])
        for i,o in enumerate(self.orbs):
            m=o[0]
            rec(full^m,i,(m,),self.q[idx[m]])
        print("root-normalized partitions",seen,"distinct orbit-count columns by length",
              {j:len(x) for j,x in cols.items()},flush=True)
        return cols

    def certify(self,cols,j):
        types=sorted(cols)
        A=np.zeros((len(self.orbs),len(types)),dtype=int)
        for i,t in enumerate(types):
            for v in t: A[v,i]+=1
        if not len(types): return
        res=linprog(np.zeros(len(types)),A_eq=A,b_eq=self.target,bounds=(0,None),method="highs")
        if not res.success:
            print("uniform conditional coupling unavailable, length",j,res.message,flush=True)
            return
        active=np.flatnonzero(res.x>1e-8)
        x=Matrix(A[:,active]).gauss_jordan_solve(Matrix(self.target))[0]
        assert all(z>=0 for z in x) and Matrix(A[:,active])*x==Matrix(self.target)
        for i in active:
            pack=cols[types[i]]
            assert sum(m.bit_count() for m in pack)==self.n and sum(pack)==self.full
            assert all(not a&b for a,b in combinations(pack,2))
            if j:
                for c in np.flatnonzero(self.lengths==j):
                    assert sum(Fraction(int(self.freq[self.idx[m],c]),self.w[m]) for m in pack)<=1
        assert sum(x)==cat(self.n-3)
        print("EXACT n,length,upper,active,largest-denom",self.n,j,sum(x),len(x),
              max(z.q for z in x),flush=True)
        return [(cols[types[i]],str(z)) for i,z in zip(active,x)]
'''
(work/"ew.py").write_text(src)
print("workspace",work,flush=True)
import sys, json
sys.path.insert(0,str(work))
from ew import Data
d=Data(13)
cols=d.partition_columns()
certs={j:d.certify(c,j) for j,c in cols.items()}
(work/"cert13.json").write_text(json.dumps(certs))
```


