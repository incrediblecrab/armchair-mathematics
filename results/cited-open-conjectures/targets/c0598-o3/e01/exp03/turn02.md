```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from functools import reduce
from operator import xor
from random import Random
import numpy as np

d = 5
iv = [(a,b) for a in range(2,d+1) for b in range(a,d+1)]
T = list(combinations_with_replacement(range(len(iv)),3))
T.sort(key=lambda t: -sum(iv[k][1]-iv[k][0] for k in t))
hard = set(T)
perm = {t: sorted(set(permutations(t))) for t in T}
def bits(z):
    while z:
        a = z & -z
        yield a.bit_length()-1
        z ^= a

def feasible_independent(t, m):
    # Three distinct labels have the three different nonzero differences.
    # A triple of distances h must satisfy triangle inequalities. Inclusion-
    # exclusion gives union size >= sum(h), regardless of triple intersection.
    rr = [range(iv[k][0],iv[k][1]+1) for k in t]
    return any(2*max(a,b,c)<=a+b+c<=m for a in rr[0] for b in rr[1] for c in rr[2])

def sig(w):
    labels = [reduce(xor,(i%4 for i in bits(x)),0) for x in w]
    assert len(set(w))==6 and all(x.bit_count()==d for x in w)
    return [(labels[i]^labels[j], d-(w[i]&w[j]).bit_count(), j==i+1)
            for i,j in combinations(range(6),2)]
def fits(S,t):
    return all((s==0 or not(iv[t[s-1]][0]<=h<=iv[t[s-1]][1]))==e for s,h,e in S)

class Test:
    def __init__(self,m,sample):
        V=[sum(1<<p for p in a) for a in combinations(range(m),d)]
        self.full_search=sample is None or sample>=len(V)
        if not self.full_search:
            V=Random(m*10000+sample).sample(V,sample)
        self.V=V
        self.all=(1<<len(V))-1
        x=np.array(V,dtype=np.uint32)
        pc=np.fromiter((i.bit_count() for i in range(1<<min(m,10))),dtype=np.uint8)
        lab=np.array([reduce(xor,(p%4 for p in bits(v)),0) for v in V],dtype=np.uint8)
        self.S=lab[:,None]^lab
        self.H=np.empty((len(x),len(x)),dtype=np.uint8)
        for i in range(0,len(x),32):
            z=x[i:i+32,None]&x
            self.H[i:i+32]=d-pc[z&1023]-pc[(z>>10)&1023]
        self.reps=range(len(V))
        if self.full_search:
            rep={}
            for i,v in enumerate(V):
                key=tuple(sum(p%4==c for p in bits(v)) for c in range(4))
                rep.setdefault(key,i)
            self.reps=list(rep.values())
    def graph(self,t):
        ok=np.ones((4,d+1),bool)
        for s,(a,b) in enumerate(map(iv.__getitem__,t),1): ok[s,a:b+1]=False
        mat=ok[self.S,self.H]
        np.fill_diagonal(mat,False)
        A=[int.from_bytes(row.tobytes(),'little') for row in np.packbits(mat,axis=1,bitorder="little")]
        B=[self.all^(a|(1<<i)) for i,a in enumerate(A)]
        return A,B
    def witness(self,A,B):
        for u in self.reps:
            for v in bits(B[u]):
                common=B[u]&B[v]
                uv=A[u]&A[v]
                if not uv: continue
                for w in bits(common):
                    F=A[w]&common
                    D=A[v]&A[w]&B[u]
                    if not F or not D: continue
                    for b in bits(uv&B[w]):
                        F1=F&B[b]
                        if F1:
                            for e in bits(D&B[b]):
                                z=F1&B[e]
                                if z:
                                    f=(z&-z).bit_length()-1
                                    return tuple(self.V[j] for j in (u,b,v,e,w,f))
        return None
    def dom(self,B):
        assert self.full_search
        for i in self.reps:
            for j,b in enumerate(B):
                if not B[i]&b: return (i,j)
        for i in self.reps:
            for j,b in enumerate(B):
                left=B[i]&b
                for k,c in enumerate(B):
                    if not left&c: return (i,j,k)
        return None

forever={t for t in hard if not feasible_independent(t,3*d)}
hard-=forever
print("d",d,"interval IDs",iv,"total",len(T),"no independent triple for any n",sorted(forever),flush=True)
for n in (3,4,5):
    m=4*n
    if not hard: break
    skip={t for t in hard if not feasible_independent(t,m)}
    work=hard-skip
    stats=Counter()
    print("n",n,"independence obstruction",len(skip),"require path search",len(work),flush=True)
    for sample in ([None] if n==3 else [650,1300,None] if n==4 else [1000,2000]):
        if not work: break
        g=Test(m,sample)
        missed=set()
        for t in T:
            if t not in work: continue
            A,B=g.graph(t)
            path=g.witness(A,B)
            if path is None:
                if g.full_search:
                    dom=g.dom(B)
                    if dom is not None:
                        assert not reduce(int.__and__,[B[j] for j in dom])
                    print("FULL PATH-FREE",n,t,"dom",None if dom is None else [hex(g.V[j]) for j in dom],flush=True)
                missed.add(t)
                continue
            S=sig(path)
            assert fits(S,t)
            covered={q for q in work if any(fits(S,p) for p in perm[q])}
            stats[sample]+=len(covered)
            work-=covered
            hard-=covered
            if len(hard)<4 or t==(2,2,2):
                print("witness",n,t,[hex(x) for x in path],len(covered),flush=True)
        print("sample",sample,"certified paths",stats[sample],"unresolved at this n",len(work),flush=True)
        del g
    print("n",n,"total still lacking a path",len(hard),"non-obstructed",sorted(work),flush=True)
print("remaining not ruled out for all sufficiently large n",sorted(hard))
```
